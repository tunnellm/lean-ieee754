import NumericalAdapterCore

/-! Reported arithmetic schedules using the same selected operations for word,
flag and numerical reasoning. Each supplier chooses its own finite guards. -/
namespace RichProof
open NumericalAdapters Providers Profiles

/-- The supported nearest-even entry of a certified operation supplier. -/
structure Selection (S W P : Type) (decode : W → Option ℝ) where
  rules : Mode → SiteSpec S W
  supplier : ReportedOp.Supplier S W P decode rules
  supported : supplier.supports .nearestEven

def Selection.chosen {S W P : Type} {decode : W → Option ℝ}
    (s : Selection S W P decode) :=
  s.supplier.select (ModePlan.uniform .nearestEven : ModePlan Unit) (fun _ => s.supported) ()

/-- The guarded finite profile belongs to the selected reported execution. -/
structure Operation {S W P X : Type} {decode : W → Option ℝ} (rep : S → X → Prop)
    (target : X → ℝ) (u eta : ℝ) extends Selection S W P decode where
  profile : toSelection.chosen.val.Profile rep
  mixed : MixedProfile target profile.model profile.guard (fun _ => u) (fun _ => eta)

structure Backend where
  W32 : Type
  W64 : Type
  P32 : Type
  P64 : Type
  decode32 : W32 → Option ℝ
  decode64 : W64 → Option ℝ
  zero32 : W32
  zero64 : W64
  zero32_finite : decode32 zero32 = some 0
  zero64_finite : decode64 zero64 = some 0
  u32 : ℝ
  eta32 : ℝ
  u64 : ℝ
  eta64 : ℝ
  u32_nonneg : 0 ≤ u32
  eta32_nonneg : 0 ≤ eta32
  u64_nonneg : 0 ≤ u64
  add32 : Operation (P := P32) (decode := decode32) (PairRep decode32) Spec.add u32 eta32
  mul32 : Operation (P := P32) (decode := decode32) (PairRep decode32) Spec.mul u32 eta32
  sub32 : Operation (P := P32) (decode := decode32) (PairRep decode32) Spec.sub u32 eta32
  div32 : Operation (P := P32) (decode := decode32) (PairRep decode32) Spec.div u32 eta32
  fma32 : Operation (P := P32) (decode := decode32) (TripleRep decode32) Spec.fma u32 eta32
  add64 : Operation (P := P64) (decode := decode64) (PairRep decode64) Spec.add u64 eta64
  widen : Selection W32 W64 P64 decode64
  widen_exact : ReportedMixed.ExactWidening decode32 widen.chosen.val
  narrow : Operation (P := P32) (decode := decode32) (ScalarRep decode64) id u32 eta32

/-- Both conclusions describe the outcome of one reported run. -/
def Accurate {ι W P : Type} {decode : W → Option ℝ} (run : ReportedSchedule ι W)
    (reader : Observation.Reader W P decode) (initial : FlagSet) (bound : ℝ → Prop) : Prop :=
  let out := Logged.observe run.log reader initial
  Reports out.flags (fun e => initial e = true ∨ ∃ event ∈ run.expected, event.2 e) ∧
    ∃ z, out.finiteOnly = some z ∧ bound z

namespace Backend
open FP (ReductionTree)
open Error DotAnalysis
open scoped BigOperators

variable (b : Backend)

abbrev add := b.add32.toSelection.chosen
abbrev mul := b.mul32.toSelection.chosen
abbrev fma := b.fma32.toSelection.chosen
abbrev addWide := b.add64.toSelection.chosen
abbrev narrowOp := b.narrow.toSelection.chosen

theorem sequential_sum {a : ℕ → b.W32} {x : ℕ → ℝ} (start n : ℕ) (initial : FlagSet)
    (hx : ∀ i ∈ List.range' start n, b.decode32 (a i) = some (x i))
    (hg : Reduction.Guards (Function.curry b.add32.profile.model)
      (Function.curry b.add32.profile.guard) 0 x (ReportedSum.sequentialShape start n)) :
    Accurate (ReportedSum.sequential b.add b.zero32 a start n) b.add.val.reader initial
      (fun z => |z - ((List.range' start n).map x).sum| ≤
        Reduction.budget (Function.curry b.add32.profile.model)
          (fun l r => b.u32 * |l+r| + b.eta32) (fun _ => 0) x
          (ReportedSum.sequentialShape start n)) :=
  ReportedSum.sequential_bound b.add b.add32.profile start n initial b.zero32_finite hx
    b.add32.mixed hg

theorem tree_sum {a : ℕ → b.W32} {x : ℕ → ℝ} (t : ReductionTree) (initial : FlagSet)
    (hx : ∀ i ∈ t.leaves, b.decode32 (a i) = some (x i))
    (hg : Reduction.Guards (Function.curry b.add32.profile.model)
      (Function.curry b.add32.profile.guard) 0 x t) :
    Accurate (ReportedSum.tree b.add b.zero32 a t) b.add.val.reader initial
      (fun z => |z - (t.leaves.map x).sum| ≤
        Reduction.budget (Function.curry b.add32.profile.model)
          (fun l r => b.u32 * |l+r| + b.eta32) (fun _ => 0) x t) :=
  ReportedSum.tree_bound b.add b.add32.profile t initial b.zero32_finite hx b.add32.mixed hg

section Dot
variable {a c : ℕ → b.W32} {x y : ℕ → ℝ} {n : ℕ}

theorem separate_dot (initial : FlagSet)
    (hx : ∀ i < n, b.decode32 (a i) = some (x i))
    (hy : ∀ i < n, b.decode32 (c i) = some (y i))
    (hg : ReportedDot.separateGuards b.mul b.add b.mul32.profile b.add32.profile x y n)
    (size : ((2*n : ℕ) : ℝ) * b.u32 < 1) :
    Accurate (ReportedDot.separate b.mul b.add b.zero32 a c n) b.add.val.reader initial
      (fun z => |z - ∑ i ∈ Finset.range n, x i*y i| ≤
        gamma b.u32 (2*n) * dotMass x y n +
          ReportedDot.separateResidual b.u32 b.eta32 b.eta32 n) :=
  ReportedDot.separate_gamma b.mul b.add b.mul32.profile b.add32.profile initial b.u32_nonneg
    b.zero32_finite hx hy b.mul32.mixed b.add32.mixed hg size

theorem fused_dot (initial : FlagSet)
    (hx : ∀ i < n, b.decode32 (a i) = some (x i))
    (hy : ∀ i < n, b.decode32 (c i) = some (y i))
    (hg : ReportedDot.fusedGuards b.fma b.fma32.profile x y n)
    (size : (n : ℝ) * b.u32 < 1) :
    Accurate (ReportedDot.fused b.fma b.zero32 a c n) b.fma.val.reader initial
      (fun z => |z - ∑ i ∈ Finset.range n, x i*y i| ≤
        gamma b.u32 n * dotMass x y n + b.eta32 * geomWeight b.u32 n) :=
  ReportedDot.fused_bound b.fma b.fma32.profile initial b.u32_nonneg b.zero32_finite
    hx hy b.fma32.mixed hg size

theorem tree_dot (t : ReductionTree) (initial : FlagSet)
    (hx : ∀ i ∈ t.leaves, b.decode32 (a i) = some (x i))
    (hy : ∀ i ∈ t.leaves, b.decode32 (c i) = some (y i))
    (hg : TreeDot.guards b.add32.profile.binding.finiteOnly b.mul32.profile.binding.finiteOnly
      t x y) :
    Accurate (ReportedDot.tree b.mul b.add b.zero32 a c t) b.add.val.reader initial
      (fun z => |z - (t.leaves.map (fun i => x i*y i)).sum| ≤
        Reduction.budget (Function.curry b.add32.profile.model)
          (fun l r => b.u32 * |l+r| + b.eta32) (fun i => b.u32 * |x i*y i| + b.eta32)
          (fun i => b.mul32.profile.model (x i,y i)) t) :=
  ReportedDot.tree_bound b.mul b.add b.mul32.profile b.add32.profile t initial b.zero32_finite
    hx hy b.mul32.mixed b.add32.mixed hg

end Dot

section Horner
open HornerAnalysis

abbrev hornerModel := ReportedHorner.model b.mul b.add b.mul32.profile b.add32.profile
abbrev hornerGuards := ReportedHorner.guards b.mul b.add b.mul32.profile b.add32.profile

variable {t a : b.W32} {cs : List b.W32} {x s : ℝ} {ys : List ℝ}

theorem separate_horner (initial : FlagSet) (ht : b.decode32 t = some x)
    (ha : b.decode32 a = some s) (hc : ListRep b.decode32 cs ys)
    (hg : sites b.hornerModel b.hornerGuards x s ys)
    (size : ((2 * ys.length : ℕ) : ℝ) * b.u32 < 1) :
    Accurate (ReportedHorner.separate b.mul b.add t a cs) b.add.val.reader initial
      (fun z => |z - Polynomial.eval x (polynomial s ys)| ≤
        gamma b.u32 (2 * ys.length) * majorant x s ys +
          residual b.u32 b.eta32 b.eta32 x ys.length) :=
  ReportedHorner.separate_bound b.mul b.add b.mul32.profile b.add32.profile ht ha hc
    b.u32_nonneg initial ⟨fun l r h => b.add32.mixed.bound (l,r) h,
      fun l r h => b.mul32.mixed.bound (l,r) h⟩ hg size

theorem fused_horner (initial : FlagSet) (ht : b.decode32 t = some x)
    (ha : b.decode32 a = some s) (hc : ListRep b.decode32 cs ys)
    (hg : FusedHorner.sites b.fma32.profile.model b.fma32.profile.guard x s ys)
    (size : (ys.length : ℝ) * b.u32 < 1) :
    Accurate (ReportedHorner.fused b.fma t a cs) b.fma.val.reader initial
      (fun z => |z - Polynomial.eval x (polynomial s ys)| ≤
        gamma b.u32 ys.length * majorant x s ys + FusedHorner.residual b.u32 b.eta32 x ys.length) :=
  ReportedHorner.fused_bound b.fma b.fma32.profile ht ha hc b.u32_nonneg initial b.fma32.mixed hg
    size

end Horner

abbrev mixedInput := ReportedMixed.input b.widen.chosen b.widen_exact

theorem mixed_sum {xs : List b.W32} {ys : List ℝ} (initial : FlagSet)
    (hx : ListRep b.decode32 xs ys)
    (hg : FoldGuards (MixedSum.step b.mixedInput b.add64.profile.binding.finiteOnly)
      (MixedSum.site b.mixedInput b.add64.profile.binding.finiteOnly) 0 ys)
    (ho : b.narrow.profile.guard
      (ys.foldl (MixedSum.step b.mixedInput b.add64.profile.binding.finiteOnly) 0)) :
    Accurate (ReportedMixed.run b.widen.chosen b.addWide b.narrowOp b.zero64 xs)
      b.narrowOp.val.reader initial (fun z =>
        (∃ y, b.decode64 (ReportedMixed.accumulate b.widen.chosen b.addWide b.zero64 xs).log.value =
          some y ∧ b.narrow.profile.guard y) ∧
        MixedError b.u32 ((1+b.u32)*MixedSum.budget 0 0 b.u64 b.eta64 0 0 ys + b.eta32) ys.sum z) := by
  obtain ⟨flags, hy, z, hz, h⟩ := ReportedMixed.bound b.widen.chosen b.addWide b.narrowOp
    b.widen_exact b.add64.profile b.narrow.profile b.u64_nonneg b.u32_nonneg b.add64.mixed
    b.narrow.mixed b.zero64_finite hx hg ho initial
  exact ⟨flags, z, hz, hy, h⟩

section Triangular
open ReportedTriangular

def triangularOperation {n : ℕ} (s : Site n) :
    Operation (P := b.P32) (decode := b.decode32) (PairRep b.decode32) (target s) b.u32 b.eta32 :=
  match s with
  | (_, .product _) => b.mul32
  | (_, .accumulate _) => b.add32
  | (_, .subtract) => b.sub32
  | (_, .divide) => b.div32

abbrev triangularOps (n : ℕ) : Operations b.decode32 b.P32
    (fun s : Site n => (b.triangularOperation s).rules .nearestEven) :=
  fun s => (b.triangularOperation s).toSelection.chosen

abbrev triangularProfiles (n : ℕ) : FiniteProfiles (b.triangularOps n) :=
  fun s => (b.triangularOperation s).profile

theorem triangular_backward {n : ℕ} (masking : Masking) (initial : FlagSet)
    {a : Fin n → Fin n → b.W32} {rhs pivot : Fin n → b.W32}
    {A : Fin n → Fin n → ℝ} {c d : Fin n → ℝ}
    (ha : MatrixRep b.decode32 a A) (hb : FunctionRep b.decode32 rhs c)
    (hd : FunctionRep b.decode32 pivot d) (upper : ∀ i j, j.val < i.val → A i j = 0)
    (hg : LoopGuards masking (model (b.triangularProfiles n)) (guard (b.triangularProfiles n)) A c d)
    (size : ((2*n+2 : ℕ) : ℝ) * b.u32 < 1) :
    let r := run (b.triangularOps n) masking b.zero32 a rhs pivot n
    r.log.value = values masking (raw (b.triangularOps n)) b.zero32 a rhs pivot n ∧
    Reports (some (Logged.finish initial r.log)) (fun f => initial f = true ∨
      ∃ e ∈ r.log.sites, ((b.triangularOperation e.site.site).rules .nearestEven).raised
        e.site.operands e.site.word f) ∧
    ∃ x : Fin n → ℝ, (∀ i, (outcome r b.add.val.reader initial i).finiteOnly = some (x i)) ∧
      BackwardError (gamma b.u32 (2*n+2)) (residualFloor b.u32 b.eta32 A d x) A c x :=
  ⟨words _ _ _ _ _ _ _,
   backward (b.triangularProfiles n) b.zero32_finite masking b.add.val.reader initial
     ha hb hd upper hg b.u32_nonneg b.eta32_nonneg (fun s => (b.triangularOperation s).mixed) size⟩

end Triangular
end Backend

end RichProof

/-- info: 'RichProof.Backend.sequential_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichProof.Backend.sequential_sum

/-- info: 'RichProof.Backend.tree_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichProof.Backend.tree_sum

/-- info: 'RichProof.Backend.separate_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichProof.Backend.separate_dot

/-- info: 'RichProof.Backend.fused_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichProof.Backend.fused_dot

/-- info: 'RichProof.Backend.tree_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichProof.Backend.tree_dot

/-- info: 'RichProof.Backend.separate_horner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichProof.Backend.separate_horner

/-- info: 'RichProof.Backend.fused_horner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichProof.Backend.fused_horner

/-- info: 'RichProof.Backend.mixed_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichProof.Backend.mixed_sum

/-- info: 'RichProof.Backend.triangular_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichProof.Backend.triangular_backward
