import NumericalAdapterCore

/-! A shared Horner proof for separately rounded multiplication and addition. -/
noncomputable section
namespace PortableHorner
open NumericalAdapters NumericalAdapters.Error NumericalAdapters.Profiles
open NumericalAdapters.HornerAnalysis

def Argument (x : ℝ) : Prop := x = 0 ∨ 1/2 ≤ x ∧ x ≤ 1
def Coefficient (c : ℝ) : Prop := 1 ≤ c ∧ c ≤ 2
def Invariant (k : ℕ) (s : ℝ) : Prop := 1/2 ≤ s ∧ s ≤ 2+3*(k : ℝ)

structure GuardBox (g : ScalarGuards) : Prop where
  mul : ∀ s x, 1/2 ≤ s → s ≤ 17 → Argument x → g.mul s x
  add : ∀ p c, -1/8 ≤ p → p ≤ 18 → Coefficient c → g.add p c

theorem preserve {m : ScalarModel} {g : ScalarGuards} {u eta x s c : ℝ} {k : ℕ}
    (hu : 0 ≤ u) (hcap : u ≤ 1/1000) (he : eta ≤ 1/1000)
    (h : MixedContracts m g u eta u eta) (hg : GuardBox g)
    (hx : Argument x) (hc : Coefficient c) (hk : k < 5) (hs : Invariant k s) :
    (g.mul s x ∧ g.add (m.mul s x) c) ∧ Invariant (k+1) (m.mulAdd s x c) := by
  have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hs14 : s ≤ 14 := by linarith [hs.2]
  have hx0 : 0 ≤ x := by rcases hx with rfl | hx; norm_num; linarith [hx.1]
  have hx1 : x ≤ 1 := by rcases hx with rfl | hx; norm_num; exact hx.2
  have hp0 : 0 ≤ s*x := mul_nonneg hs0 hx0
  have hps : s*x ≤ s := by nlinarith
  have gm := hg.mul s x hs.1 (by linarith) hx
  have hm := h.mul s x gm
  have hmb : u*|s*x|+eta ≤ 1/8 := by
    rw [abs_of_nonneg hp0]
    have ht := mul_le_mul_of_nonneg_right hcap hp0
    nlinarith
  have hmp := abs_le.mp (hm.trans hmb)
  have plo : -1/8 ≤ m.mul s x := by linarith [hmp.1]
  have phi : m.mul s x ≤ s+1/8 := by linarith [hmp.2]
  have ga := hg.add (m.mul s x) c plo (by linarith) hc
  have ha := h.add (m.mul s x) c ga
  have sumlo : 7/8 ≤ m.mul s x+c := by linarith [hc.1]
  have sumhi : m.mul s x+c ≤ 20 := by linarith [hc.2]
  have hab : u*|m.mul s x+c|+eta ≤ 1/4 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ m.mul s x+c)]
    have ht := mul_le_mul_of_nonneg_right hcap (show 0 ≤ m.mul s x+c by linarith)
    nlinarith
  have hap := abs_le.mp (ha.trans hab)
  refine ⟨⟨gm,ga⟩, ?_⟩
  change 1/2 ≤ m.add (m.mul s x) c ∧ m.add (m.mul s x) c ≤ 2+3*((k+1 : ℕ) : ℝ)
  push_cast
  constructor <;> linarith [hap.1,hap.2,hc.2,hs.2]

theorem domain {m : ScalarModel} {g : ScalarGuards} {u eta x a : ℝ}
    (hu : 0 ≤ u) (hcap : u ≤ 1/1000) (he : eta ≤ 1/1000)
    (h : MixedContracts m g u eta u eta) (hg : GuardBox g)
    (hx : Argument x) (ha : Coefficient a) (cs : List ℝ)
    (hcs : ∀ c ∈ cs, Coefficient c) (hlen : cs.length ≤ 5) :
    sites m g x a cs ∧ Invariant cs.length (rounded m x a cs) := by
  have hi : Invariant 0 a := by
    simp only [Invariant,Nat.cast_zero,mul_zero,add_zero]
    constructor <;> linarith [ha.1,ha.2]
  simpa only [Nat.zero_add, HornerAnalysis.sites, HornerAnalysis.rounded] using foldGuards_of_bounded_invariant (P := Invariant) (input := Coefficient)
    (limit := 5) (fun k s c hk hc hs => preserve hu hcap he h hg hx hc hk hs)
    hcs (n := 0) (s := a) (by simpa using hlen) hi

theorem mixed_execution {α : Type*} {exec : ScalarExecution α}
    {m : ScalarModel} {g : ScalarGuards} {u eta x s : ℝ}
    (hu : 0 ≤ u) (hcap : u ≤ 1/1000) (he : eta ≤ 1/1000)
    (hr : RealizesOn exec m g) (h : MixedContracts m g u eta u eta) (box : GuardBox g)
    {t a : α} {cs : List α} {bs : List ℝ}
    (ht : exec.decode t = some x) (ha : exec.decode a = some s)
    (hc : ListRep exec.decode cs bs) (hx : Argument x) (hs : Coefficient s)
    (hb : ∀ b ∈ bs, Coefficient b) (hlen : bs.length ≤ 5)
    (hsize : ((2*bs.length : ℕ) : ℝ)*u < 1) :
    ∃ r, exec.decode (execution exec t a cs) = some r ∧
      |r-Polynomial.eval x (polynomial s bs)| ≤
        gamma u (2*bs.length)*majorant x s bs + residual u eta eta x bs.length :=
  mixed_execution_gamma hu hr h ht ha hc (domain hu hcap he h box hx hs bs hb hlen).1 hsize

theorem relative_execution {α : Type*} {exec : ScalarExecution α}
    {m : ScalarModel} {g : ScalarGuards} {u x s : ℝ}
    (hu : 0 ≤ u) (hcap : u ≤ 1/1000)
    (hr : RealizesOn exec m g) (h : RelativeContracts m g u u) (box : GuardBox g)
    {t a : α} {cs : List α} {bs : List ℝ}
    (ht : exec.decode t = some x) (ha : exec.decode a = some s)
    (hc : ListRep exec.decode cs bs) (hx : Argument x) (hs : Coefficient s)
    (hb : ∀ b ∈ bs, Coefficient b) (hlen : bs.length ≤ 5)
    (hsize : ((2*bs.length : ℕ) : ℝ)*u < 1) :
    ∃ r, exec.decode (execution exec t a cs) = some r ∧
      |r-Polynomial.eval x (polynomial s bs)| ≤ gamma u (2*bs.length)*majorant x s bs := by
  have hm : MixedContracts m g u 0 u 0 :=
    ⟨fun x y hg => relative_mixed (h.add x y hg) le_rfl,
      fun x y hg => relative_mixed (h.mul x y hg) le_rfl⟩
  exact relative_execution_gamma hu hr h ht ha hc
    (domain hu hcap (by norm_num) hm box hx hs bs hb hlen).1 hsize


def separatedGuards (g : ScalarGuards) (margin : ℝ) : ScalarGuards where
  add := fun x y => g.add x y ∧ (x+y = 0 ∨ margin ≤ |x+y|)
  mul := fun x y => g.mul x y ∧ (x*y = 0 ∨ margin ≤ |x*y|)

theorem separated_box {g : ScalarGuards} {margin : ℝ}
    (box : GuardBox g) (hm : margin ≤ 1/4) : GuardBox (separatedGuards g margin) := by
  constructor
  · intro s x hslo hshi hx
    refine ⟨box.mul s x hslo hshi hx, ?_⟩
    rcases hx with rfl | ⟨hxlo,hxhi⟩
    · left; ring
    · right
      rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
      nlinarith
  · intro p c hp hphi hc
    refine ⟨box.add p c hp hphi hc, Or.inr ?_⟩
    rw [abs_of_nonneg (show 0 ≤ p+c by linarith [hc.1])]
    linarith [hc.1]

theorem separated_realizes {α : Type*} {exec : ScalarExecution α} {m : ScalarModel}
    {g : ScalarGuards} (h : RealizesOn exec m g) (margin : ℝ) :
    RealizesOn exec m (separatedGuards g margin) :=
  ⟨fun a b x y ha hb hg => h.add a b x y ha hb hg.1,
    fun a b x y ha hb hg => h.mul a b x y ha hb hg.1⟩

theorem separated_relative {m : ScalarModel} {g : ScalarGuards} {u eta margin : ℝ}
    (hu : 0 ≤ u) (he : 0 ≤ eta) (hm : 0 < margin)
    (h : MixedContracts m g u eta u eta)
    (zeroAdd : ∀ x y, x+y = 0 → m.add x y = 0)
    (zeroMul : ∀ x y, x*y = 0 → m.mul x y = 0) :
    RelativeContracts m (separatedGuards g margin) (u+eta/margin) (u+eta/margin) := by
  have hbudget := add_nonneg hu (div_nonneg he hm.le)
  constructor
  · intro x y hg
    rcases hg.2 with hz | hl
    · exact exact_relative hbudget (by change m.add x y = x+y; rw [zeroAdd x y hz,hz])
    · exact mixed_relative_of_separated hu he hm hl (h.add x y hg.1)
  · intro x y hg
    rcases hg.2 with hz | hl
    · exact exact_relative hbudget (by change m.mul x y = x*y; rw [zeroMul x y hz,hz])
    · exact mixed_relative_of_separated hu he hm hl (h.mul x y hg.1)

theorem relative_from_mixed {α : Type*} {exec : ScalarExecution α}
    {m : ScalarModel} {g : ScalarGuards} {u eta margin x s : ℝ}
    (hu : 0 ≤ u) (he : 0 ≤ eta) (hm : 0 < margin) (hmcap : margin ≤ 1/4)
    (hcap : u ≤ 1/1000) (hecap : eta ≤ 1/1000)
    (hr : RealizesOn exec m g) (h : MixedContracts m g u eta u eta) (box : GuardBox g)
    (zeroAdd : ∀ x y, x+y = 0 → m.add x y = 0)
    (zeroMul : ∀ x y, x*y = 0 → m.mul x y = 0)
    {t a : α} {cs : List α} {bs : List ℝ}
    (ht : exec.decode t = some x) (ha : exec.decode a = some s)
    (hc : ListRep exec.decode cs bs) (hx : Argument x) (hs : Coefficient s)
    (hb : ∀ b ∈ bs, Coefficient b) (hlen : bs.length ≤ 5)
    (hsize : ((2*bs.length : ℕ) : ℝ)*(u+eta/margin) < 1) :
    ∃ r, exec.decode (execution exec t a cs) = some r ∧
      |r-Polynomial.eval x (polynomial s bs)| ≤
        gamma (u+eta/margin) (2*bs.length)*majorant x s bs := by
  have mixedSeparated : MixedContracts m (separatedGuards g margin) u eta u eta :=
    ⟨fun x y hg => h.add x y hg.1, fun x y hg => h.mul x y hg.1⟩
  have hg := (domain hu hcap hecap mixedSeparated (separated_box box hmcap) hx hs bs hb hlen).1
  exact relative_execution_gamma (add_nonneg hu (div_nonneg he hm.le))
    (separated_realizes hr margin) (separated_relative hu he hm h zeroAdd zeroMul)
    ht ha hc hg hsize

theorem two_margins {u eta : ℝ} (he : 0 ≤ eta) :
    u+eta/(1/4 : ℝ) ≤ u+eta/(1/8 : ℝ) ∧
    u+eta/(1/4 : ℝ) = u+4*eta ∧ u+eta/(1/8 : ℝ) = u+8*eta := by
  refine ⟨separated_budget_antitone he (by norm_num) (by norm_num), ?_, ?_⟩ <;> ring



namespace Hybrid
open NumericalAdapters.Heterogeneous
def choose (relative mixed : ScalarGuards) (i : ℕ) : ScalarGuards :=
  if i ≤ 1 then relative else mixed
def guards (relative mixed : ScalarGuards) (i : ℕ) : ScalarGuards where
  add := (choose relative mixed i).add
  mul := fun x y => y = 0 ∧ (choose relative mixed i).mul x y
def mulBudget (u : ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else u
def floor (eta : ℝ) (i : ℕ) : ℝ := if i ≤ 1 then 0 else eta

theorem execution {α : Type*} {exec : ScalarExecution α} {m : ScalarModel}
    {relative mixed : ScalarGuards} {u eta s : ℝ}
    (hu : 0 ≤ u) (hcap : u ≤ 1/1000) (he : 0 ≤ eta) (hecap : eta ≤ 1/1000)
    (hr : RealizesOn exec m relative) (hm : RealizesOn exec m mixed)
    (er : RelativeContracts m relative u u) (em : MixedContracts m mixed u eta u eta)
    (br : GuardBox relative) (bm : GuardBox mixed)
    (zeroMul : ∀ x, m.mul x 0 = 0)
    {initial : α} (hi : exec.decode initial = some s) (hs : Coefficient s)
    {words : List (StoredSite α)} {sites : List Site}
    (inputs : List.Forall₂ (fun a b => a.1 = b.1 ∧
      exec.decode a.2.1 = some b.2.1 ∧ exec.decode a.2.2 = some b.2.2) words sites)
    (domain : ∀ site ∈ sites, site.2.1 = 0 ∧ Coefficient site.2.2)
    (hlen : sites.length ≤ 5) :
    exec.decode (words.foldl (Heterogeneous.execute (fun _ => exec.add) (fun _ => exec.mul)) initial) =
        some (sites.foldl (Heterogeneous.step (fun _ => m)) s) ∧
    FoldGuards (Heterogeneous.step (fun _ => m))
      (Audit (fun _ => m) (fun _ _ _ => u) (fun i _ _ => floor eta i)
        (fun i _ _ => mulBudget u i) (fun i _ _ => floor eta i)) s sites := by
  have eChoose : ∀ i, MixedContracts m (choose relative mixed i) u eta u eta := by
    intro i
    unfold choose
    split
    · exact ⟨fun x y hg => relative_mixed (er.add x y hg) he,
        fun x y hg => relative_mixed (er.mul x y hg) he⟩
    · exact em
  have bChoose : ∀ i, GuardBox (choose relative mixed i) := by
    intro i
    unfold choose
    split
    · exact br
    · exact bm
  have initialInvariant : Invariant 0 s := by
    simp only [Invariant,Nat.cast_zero,mul_zero,add_zero]
    constructor <;> linarith [hs.1,hs.2]
  have preservation : ∀ k s site, k < 5 →
      (site.2.1 = 0 ∧ Coefficient site.2.2) → Invariant k s →
      Heterogeneous.Guards (fun _ => m) (guards relative mixed) s site ∧
        Invariant (k+1) (Heterogeneous.step (fun _ => m) s site) := by
    intro k s site hk hb hs
    obtain ⟨hg,hp⟩ := preserve hu hcap hecap (eChoose site.1) (bChoose site.1)
      (x := 0) (Or.inl rfl) hb.2 hk hs
    simpa only [Heterogeneous.Guards,Heterogeneous.step,guards,hb.1,and_assoc] using
      (show (True ∧ (choose relative mixed site.1).mul s 0) ∧
        (choose relative mixed site.1).add (m.mul s 0) site.2.2 ∧
        Invariant (k+1) (m.mulAdd s 0 site.2.2) from ⟨⟨trivial,hg.1⟩,hg.2,hp⟩)
  have hg := (foldGuards_of_bounded_invariant (P := Invariant)
    (input := fun site : Site => site.2.1 = 0 ∧ Coefficient site.2.2)
    (limit := 5) preservation domain (n := 0) (s := s)
    (by simpa using hlen) initialInvariant).1
  refine fold_execution exec.decode (fun _ => exec.add) (fun _ => exec.mul)
    (fun _ => m) (guards relative mixed) _ _ _ _ ?_ ?_ ?_
    (fun _ _ _ _ => hu) hi inputs hg
  · intro i
    constructor
    · intro a b x y ha hb hg
      by_cases h : i ≤ 1
      · exact hr.add a b x y ha hb (by simpa [guards,choose,h] using hg)
      · exact hm.add a b x y ha hb (by simpa [guards,choose,h] using hg)
    · intro a b x y ha hb hg
      by_cases h : i ≤ 1
      · exact hr.mul a b x y ha hb (by simpa [guards,choose,h] using hg.2)
      · exact hm.mul a b x y ha hb (by simpa [guards,choose,h] using hg.2)
  · intro i p z hg
    by_cases h : i ≤ 1
    · simp only [floor,h,if_true]
      exact .relative (er.add p z (by simpa [guards,choose,h] using hg))
    · simp only [floor,h,if_false]
      exact .mixed (em.add p z (by simpa [guards,choose,h] using hg))
  · intro i x y hg
    by_cases hz : i = 0
    · subst i
      simp only [mulBudget,if_true,floor,show (0 : ℕ) ≤ 1 by decide]
      exact .exact (by change m.mul x y = x*y; rw [hg.1,zeroMul];ring)
    · by_cases h : i ≤ 1
      · simp only [mulBudget,hz,if_false,floor,h,if_true]
        exact .relative (er.mul x y (by simpa [guards,choose,h] using hg.2))
      · simp only [mulBudget,hz,if_false,floor,h]
        exact .mixed (em.mul x y (by simpa [guards,choose,h] using hg.2))
end Hybrid

end PortableHorner

/-- info: 'PortableHorner.preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHorner.preserve

/-- info: 'PortableHorner.domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHorner.domain

/-- info: 'PortableHorner.relative_from_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHorner.relative_from_mixed

/-- info: 'PortableHorner.two_margins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHorner.two_margins

/-- info: 'PortableHorner.Hybrid.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableHorner.Hybrid.execution
