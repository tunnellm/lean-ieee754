import NumericalAdapters.ReportedSum
import NumericalAdapters.DotAnalysis

/-! Zero-started separate and fused dot chains, and a fixed tree with one
rounded product per leaf. Each schedule requests only the operations it runs. -/

noncomputable section
namespace NumericalAdapters.ReportedDot
open FP Providers Profiles DotAnalysis Error
open scoped BigOperators

inductive Step where
  | product (i : ℕ)
  | accumulate (i : ℕ)
  | fused (i : ℕ)
  deriving DecidableEq

inductive TreeStep where
  | product (i : ℕ)
  | add
  deriving DecidableEq

variable {W : Type} {P : Type*} {decode : W → Option ℝ}
    {ms as : SiteSpec (W × W) W} {fs : SiteSpec (W × W × W) W}
    (mul : { op : ReportedOp (W × W) W P decode // op.Refines ms })
    (add : { op : ReportedOp (W × W) W P decode // op.Refines as })
    (fma : { op : ReportedOp (W × W × W) W P decode // op.Refines fs })

private def chain {ι : Type*} (step : ℕ → W → ReportedSchedule ι W) (zero : W) :
    ℕ → ReportedSchedule ι W
  | 0 => .pure zero
  | i + 1 => (chain step zero i).bind (step i)

private theorem chain_log {ι : Type*} (step : ℕ → W → ReportedSchedule ι W)
    (zero : W) (n : ℕ) :
    (chain step zero n).log =
      n.rec (Logged.pure zero) (fun i r => r.bind (fun s => (step i s).log)) := by
  induction n with
  | zero => rfl
  | succ i ih =>
    change Logged.bind (chain step zero i).log (fun _ => (step i (chain step zero i).log.value).log) = _
    rw [ih]
    rfl

private theorem chain_word {ι : Type*} (step : ℕ → W → ReportedSchedule ι W)
    (zero : W) (n : ℕ) :
    (chain step zero n).log.value = n.rec zero (fun i s => (step i s).log.value) := by
  induction n with
  | zero => rfl
  | succ i ih =>
    change (step i (chain step zero i).log.value).log.value = _
    rw [ih]

private theorem chain_order {ι : Type*} (step : ℕ → W → ReportedSchedule ι W) (zero : W)
    (labels : ℕ → List ι) (h : ∀ i s, (step i s).log.sites.map FlagEvent.site = labels i)
    (n : ℕ) :
    (chain step zero n).log.sites.map FlagEvent.site = (List.range n).flatMap labels := by
  induction n with
  | zero => rfl
  | succ i ih =>
    simp [chain, ReportedSchedule.bind, Logged.bind, SiteComposition.Recorded.andThen,
      h, ih, List.range_succ]

def separate (zero : W) (a b : ℕ → W) (n : ℕ) : ReportedSchedule Step W :=
  chain (fun i s => (ReportedSchedule.emit (.product i) mul (a i,b i)).bind
    (fun p => .emit (.accumulate i) add (s,p))) zero n

def fused (zero : W) (a b : ℕ → W) (n : ℕ) : ReportedSchedule Step W :=
  chain (fun i s => .emit (.fused i) fma (a i,b i,s)) zero n

def tree (zero : W) (a b : ℕ → W) (t : ReductionTree) : ReportedSchedule TreeStep W :=
  ReportedSchedule.tree zero (fun i => .emit (.product i) mul (a i,b i))
    (fun l r => .emit .add add (l,r)) t

theorem separate_log (zero : W) (a b : ℕ → W) (n : ℕ) :
    (separate mul add zero a b n).log =
      n.rec (Logged.pure zero) (fun i r => r.bind (fun s =>
        (mul.val.record (.product i) (a i,b i)).bind (fun p =>
          add.val.record (.accumulate i) (s,p)))) := by
  rw [separate, chain_log]
  rfl

theorem fused_log (zero : W) (a b : ℕ → W) (n : ℕ) :
    (fused fma zero a b n).log =
      n.rec (Logged.pure zero) (fun i r => r.bind (fun s => fma.val.record (.fused i) (a i,b i,s))) :=
  chain_log _ _ _

theorem tree_log (zero : W) (a b : ℕ → W) (t : ReductionTree) :
    (tree mul add zero a b t).log =
      Logged.tree (Logged.pure zero) (fun i => mul.val.record (.product i) (a i,b i))
        (fun l r => add.val.record .add (l,r)) t :=
  ReportedSchedule.tree_log _ _ _ _

theorem separate_word (zero : W) (a b : ℕ → W) (n : ℕ) :
    (separate mul add zero a b n).log.value =
      n.rec zero (fun i s => (add.val.run (s,(mul.val.run (a i,b i)).1)).1) :=
  chain_word _ _ _

theorem fused_word (zero : W) (a b : ℕ → W) (n : ℕ) :
    (fused fma zero a b n).log.value = n.rec zero (fun i s => (fma.val.run (a i,b i,s)).1) :=
  chain_word _ _ _

theorem separate_order (zero : W) (a b : ℕ → W) (n : ℕ) :
    (separate mul add zero a b n).log.sites.map FlagEvent.site =
      (List.range n).flatMap (fun i => [.product i, .accumulate i]) := by
  rw [separate, chain_order _ _ (fun i => [.product i, .accumulate i]) (fun _ _ => rfl)]

theorem fused_order (zero : W) (a b : ℕ → W) (n : ℕ) :
    (fused fma zero a b n).log.sites.map FlagEvent.site = (List.range n).map Step.fused := by
  rw [fused, chain_order _ _ (fun i => [.fused i]) (fun _ _ => rfl)]
  induction (List.range n) <;> simp_all

theorem tree_order (zero : W) (a b : ℕ → W) (t : ReductionTree) :
    (tree mul add zero a b t).log.sites.map FlagEvent.site =
      ReportedSchedule.treeSites (fun i => [.product i]) [.add] t := by
  rw [tree, ReportedSchedule.tree_order _ _ _ (fun i => [.product i]) [.add]
    (fun _ => rfl) (fun _ _ => rfl)]

variable (pm : mul.val.Profile (PairRep decode)) (pa : add.val.Profile (PairRep decode))
    (pf : fma.val.Profile (TripleRep decode))

theorem tree_word (zero : W) (a b : ℕ → W) (t : ReductionTree) :
    (tree mul add zero a b t).log.value =
      t.eval zero (fun l r => (add.val.run (l,r)).1) (fun i => (mul.val.run (a i,b i)).1) :=
  ReportedSchedule.tree_word _ _ _ _

theorem tree_bound {zero : W} {a b : ℕ → W} {x y : ℕ → ℝ} {u v etaAdd etaMul : ℝ}
    (t : ReductionTree) (initial : FlagSet) (hz : decode zero = some 0)
    (hx : ∀ i ∈ t.leaves, decode (a i) = some (x i))
    (hy : ∀ i ∈ t.leaves, decode (b i) = some (y i))
    (hm : MixedProfile Spec.mul pm.model pm.guard (fun _ => v) (fun _ => etaMul))
    (ha : MixedProfile Spec.add pa.model pa.guard (fun _ => u) (fun _ => etaAdd))
    (hg : TreeDot.guards pa.binding.finiteOnly pm.binding.finiteOnly t x y) :
    let run := tree mul add zero a b t
    let r := Logged.observe run.log add.val.reader initial
    Reports r.flags (fun e => initial e = true ∨ ∃ i ∈ run.expected, i.2 e) ∧
    ∃ z, r.finiteOnly = some z ∧
      |z - (t.leaves.map (fun i => x i * y i)).sum| ≤
        Reduction.budget (Function.curry pa.model) (fun l r => u * |l+r| + etaAdd)
          (fun i => v * |x i * y i| + etaMul) (fun i => pm.model (x i,y i)) t := by
  refine ⟨ReportedSchedule.finish _ _ _, ?_⟩
  rw [Logged.observe_finite, tree_word]
  exact TreeDot.mixed pa.binding.finiteOnly pm.binding.finiteOnly ha hm hz t hx hy hg

def separateModel (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  n.rec 0 (fun i s => pa.model (s,pm.model (x i,y i)))

def fusedModel (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  n.rec 0 (fun i s => pf.model (x i,y i,s))

def separateGuards (x y : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i < n, pm.guard (x i,y i) ∧
    pa.guard (separateModel mul add pm pa x y i, pm.model (x i,y i))

def fusedGuards (x y : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i < n, pf.guard (x i,y i,fusedModel fma pf x y i)

variable {zero : W} {a b : ℕ → W} {x y : ℕ → ℝ} {n : ℕ}

theorem separate_transfer (hz : decode zero = some 0)
    (hx : ∀ i < n, decode (a i) = some (x i)) (hy : ∀ i < n, decode (b i) = some (y i))
    (hg : separateGuards mul add pm pa x y n) :
    decode (separate mul add zero a b n).log.value = some (separateModel mul add pm pa x y n) := by
  rw [separate_word]
  induction n with
  | zero => exact hz
  | succ i ih =>
    have h := hg i (Nat.lt_succ_self i)
    exact pa.realizes _ _ ⟨ih (fun j hj => hx j (Nat.lt_succ_of_lt hj))
      (fun j hj => hy j (Nat.lt_succ_of_lt hj)) (fun j hj => hg j (Nat.lt_succ_of_lt hj)),
      pm.realizes _ _ ⟨hx i (Nat.lt_succ_self i), hy i (Nat.lt_succ_self i)⟩ h.1⟩ h.2

theorem fused_transfer (hz : decode zero = some 0)
    (hx : ∀ i < n, decode (a i) = some (x i)) (hy : ∀ i < n, decode (b i) = some (y i))
    (hg : fusedGuards fma pf x y n) :
    decode (fused fma zero a b n).log.value = some (fusedModel fma pf x y n) := by
  rw [fused_word]
  induction n with
  | zero => exact hz
  | succ i ih =>
    exact pf.realizes _ _ ⟨hx i (Nat.lt_succ_self i), hy i (Nat.lt_succ_self i),
      ih (fun j hj => hx j (Nat.lt_succ_of_lt hj)) (fun j hj => hy j (Nat.lt_succ_of_lt hj))
        (fun j hj => hg j (Nat.lt_succ_of_lt hj))⟩ (hg i (Nat.lt_succ_self i))

/-- Separate product and addition floors, with the product floor amplified by
the addition at the same index and both floors amplified by later additions. -/
def separateResidual (u etaMul etaAdd : ℝ) (n : ℕ) : ℝ :=
  ((1 + u) * etaMul + etaAdd) * geomWeight u n

theorem separateResidual_same (u eta : ℝ) (n : ℕ) :
    separateResidual u eta eta n = dotResidual u eta n := by
  unfold separateResidual dotResidual
  ring

private theorem prefix_mixed_error {u floor : ℝ} (hu : 0 ≤ u)
    (x y s : ℕ → ℝ) (hs : s 0 = 0) (k n : ℕ) (hk : 1 ≤ k)
    (step : ∀ i < n,
      |s (i+1) - ∑ j ∈ Finset.range (i+1), x j * y j| ≤
        (1+u) * |s i - ∑ j ∈ Finset.range i, x j * y j| +
          u * dotMass x y i + growth u k * |x i * y i| + floor) :
    |s n - ∑ j ∈ Finset.range n, x j * y j| ≤
      growth u (k*n) * dotMass x y n + floor * geomWeight u n := by
  induction n with
  | zero => simp [hs, dotMass]
  | succ i ih =>
    have hprev := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    have hstep := step i (Nat.lt_succ_self i)
    have hg := growth_mono hu (show k*i + 1 ≤ k*(i+1) by rw [Nat.mul_succ]; omega)
    have hg' := growth_mono hu (show k ≤ k*(i+1) by rw [Nat.mul_succ]; omega)
    have hgrow : growth u (k*i+1) = (1+u) * growth u (k*i) + u := by
      simp [growth, pow_succ]
      ring
    rw [hgrow] at hg
    have hmass := mul_le_mul_of_nonneg_right hg (dotMass_nonneg x y i)
    have hterm := mul_le_mul_of_nonneg_right hg' (abs_nonneg (x i*y i))
    rw [show dotMass x y (i+1) = dotMass x y i + |x i*y i| by
      simp [dotMass, Finset.sum_range_succ], geomWeight_succ]
    nlinarith [mul_le_mul_of_nonneg_left hprev (show 0 ≤ 1+u by linarith)]

private theorem separate_error {u etaMul etaAdd : ℝ} (hu : 0 ≤ u)
    (hm : MixedProfile Spec.mul pm.model pm.guard (fun _ => u) (fun _ => etaMul))
    (ha : MixedProfile Spec.add pa.model pa.guard (fun _ => u) (fun _ => etaAdd))
    (hg : separateGuards mul add pm pa x y n) :
    |separateModel mul add pm pa x y n - ∑ i ∈ Finset.range n, x i * y i| ≤
      growth u (2*n) * dotMass x y n + separateResidual u etaMul etaAdd n := by
  apply prefix_mixed_error hu x y _ rfl 2 n (by decide)
  intro i hi
  have hp := hm.bound (x i,y i) (hg i hi).1
  have hadd := ha.bound (separateModel mul add pm pa x y i, pm.model (x i,y i)) (hg i hi).2
  have he := MixedError.add hu (a := ∑ j ∈ Finset.range i, x j * y j) le_rfl hp hadd
  simp only [Spec.mul] at he
  have hmag : |(∑ j ∈ Finset.range i, x j * y j) + x i*y i| ≤
      dotMass x y i + |x i*y i| :=
    (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
  have htwo : growth u 2 = (1+u)*u + u := by simp [growth]; ring
  rw [Finset.sum_range_succ, htwo]
  rw [show separateModel mul add pm pa x y (i+1) =
    pa.model (separateModel mul add pm pa x y i, pm.model (x i,y i)) from rfl]
  nlinarith [mul_le_mul_of_nonneg_left hmag hu]

private theorem fused_error {u eta : ℝ} (hu : 0 ≤ u)
    (he : MixedProfile Spec.fma pf.model pf.guard (fun _ => u) (fun _ => eta))
    (hg : fusedGuards fma pf x y n) :
    |fusedModel fma pf x y n - ∑ i ∈ Finset.range n, x i * y i| ≤
      growth u n * dotMass x y n + eta * geomWeight u n := by
  have bound := prefix_mixed_error (floor := eta) hu x y (fusedModel fma pf x y) rfl 1 n le_rfl
  rw [show growth u n = growth u (1*n) by simp]
  refine bound ?_
  intro i hi
  have hround := he.bound (x i,y i,fusedModel fma pf x y i) (hg i hi)
  have hmix : MixedError u eta (fusedModel fma pf x y i + x i*y i)
      (fusedModel fma pf x y (i+1)) := by
    change MixedError u eta _ (pf.model (x i,y i,fusedModel fma pf x y i))
    simpa [MixedError, Spec.fma, add_comm] using hround
  have h := MixedError.add hu (a := ∑ j ∈ Finset.range i, x j * y j)
    (b := x i*y i) (Eb := 0) le_rfl (by simp) hmix
  have hmag : |(∑ j ∈ Finset.range i, x j * y j) + x i*y i| ≤
      dotMass x y i + |x i*y i| :=
    (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
  rw [Finset.sum_range_succ, show growth u 1 = u by simp [growth]]
  nlinarith [mul_le_mul_of_nonneg_left hmag hu]

theorem separate_bound {u etaMul etaAdd : ℝ} (initial : FlagSet) (hu : 0 ≤ u)
    (hz : decode zero = some 0)
    (hx : ∀ i < n, decode (a i) = some (x i)) (hy : ∀ i < n, decode (b i) = some (y i))
    (hm : MixedProfile Spec.mul pm.model pm.guard (fun _ => u) (fun _ => etaMul))
    (ha : MixedProfile Spec.add pa.model pa.guard (fun _ => u) (fun _ => etaAdd))
    (hg : separateGuards mul add pm pa x y n) :
    let run := separate mul add zero a b n
    let r := Logged.observe run.log add.val.reader initial
    Reports r.flags (fun e => initial e = true ∨ ∃ i ∈ run.expected, i.2 e) ∧
    ∃ z, r.finiteOnly = some z ∧
      |z - ∑ i ∈ Finset.range n, x i*y i| ≤
        growth u (2*n) * dotMass x y n + separateResidual u etaMul etaAdd n := by
  refine ⟨ReportedSchedule.finish _ _ _, _, ?_, separate_error mul add pm pa hu hm ha hg⟩
  rw [Logged.observe_finite]
  exact separate_transfer mul add pm pa hz hx hy hg

theorem separate_gamma {u etaMul etaAdd : ℝ} (initial : FlagSet) (hu : 0 ≤ u)
    (hz : decode zero = some 0)
    (hx : ∀ i < n, decode (a i) = some (x i)) (hy : ∀ i < n, decode (b i) = some (y i))
    (hm : MixedProfile Spec.mul pm.model pm.guard (fun _ => u) (fun _ => etaMul))
    (ha : MixedProfile Spec.add pa.model pa.guard (fun _ => u) (fun _ => etaAdd))
    (hg : separateGuards mul add pm pa x y n) (size : ((2*n : ℕ) : ℝ) * u < 1) :
    let run := separate mul add zero a b n
    let r := Logged.observe run.log add.val.reader initial
    Reports r.flags (fun e => initial e = true ∨ ∃ i ∈ run.expected, i.2 e) ∧
    ∃ z, r.finiteOnly = some z ∧
      |z - ∑ i ∈ Finset.range n, x i*y i| ≤
        gamma u (2*n) * dotMass x y n + separateResidual u etaMul etaAdd n := by
  obtain ⟨hf, z, hz', he⟩ := separate_bound mul add pm pa initial hu hz hx hy hm ha hg
  exact ⟨hf, z, hz', he.trans (add_le_add
    (mul_le_mul_of_nonneg_right (growth_le_gamma hu _ size) (dotMass_nonneg x y n)) le_rfl)⟩

theorem fused_bound {u eta : ℝ} (initial : FlagSet) (hu : 0 ≤ u)
    (hz : decode zero = some 0)
    (hx : ∀ i < n, decode (a i) = some (x i)) (hy : ∀ i < n, decode (b i) = some (y i))
    (he : MixedProfile Spec.fma pf.model pf.guard (fun _ => u) (fun _ => eta))
    (hg : fusedGuards fma pf x y n) (size : (n : ℝ) * u < 1) :
    let run := fused fma zero a b n
    let r := Logged.observe run.log fma.val.reader initial
    Reports r.flags (fun e => initial e = true ∨ ∃ i ∈ run.expected, i.2 e) ∧
    ∃ z, r.finiteOnly = some z ∧
      |z - ∑ i ∈ Finset.range n, x i*y i| ≤ gamma u n * dotMass x y n + eta * geomWeight u n := by
  refine ⟨ReportedSchedule.finish _ _ _, _, ?_, (fused_error fma pf hu he hg).trans ?_⟩
  · rw [Logged.observe_finite]
    exact fused_transfer fma pf hz hx hy hg
  · exact add_le_add
      (mul_le_mul_of_nonneg_right (growth_le_gamma hu _ size) (dotMass_nonneg x y n)) le_rfl

/-- Sum the local FMA charges at the actual rounded prefixes. This bound is
available for every chain length, with each fused range guard retained. -/
theorem fused_local_bound {u eta : ℝ} (initial : FlagSet)
    (hz : decode zero = some 0)
    (hx : ∀ i < n, decode (a i) = some (x i)) (hy : ∀ i < n, decode (b i) = some (y i))
    (he : MixedProfile Spec.fma pf.model pf.guard (fun _ => u) (fun _ => eta))
    (hg : fusedGuards fma pf x y n) :
    let run := fused fma zero a b n
    let r := Logged.observe run.log fma.val.reader initial
    Reports r.flags (fun e => initial e = true ∨ ∃ i ∈ run.expected, i.2 e) ∧
    ∃ z, r.finiteOnly = some z ∧
      |z - ∑ i ∈ Finset.range n, x i*y i| ≤
        ∑ i ∈ Finset.range n, (u * |x i*y i + fusedModel fma pf x y i| + eta) := by
  refine ⟨ReportedSchedule.finish _ _ _, fusedModel fma pf x y n, ?_, ?_⟩
  · rw [Logged.observe_finite]
    exact fused_transfer fma pf hz hx hy hg
  · clear hx hy
    induction n with
    | zero => simp [fusedModel]
    | succ i ih =>
      have previous := ih (fun j hj => hg j (Nat.lt_succ_of_lt hj))
      have site := he.bound (x i,y i,fusedModel fma pf x y i) (hg i (Nat.lt_succ_self i))
      change |fusedModel fma pf x y (i+1) - (∑ j ∈ Finset.range (i+1), x j*y j)| ≤ _
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      change |pf.model (x i,y i,fusedModel fma pf x y i) -
        ((∑ j ∈ Finset.range i, x j*y j) + x i*y i)| ≤ _
      simp only [MixedError, Spec.fma] at site
      rw [abs_le] at previous site ⊢
      constructor <;> linarith

end NumericalAdapters.ReportedDot
