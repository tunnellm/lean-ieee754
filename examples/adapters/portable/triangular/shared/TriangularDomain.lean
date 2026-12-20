import TriangularProof

/-! A quantified two-row input domain. The weak domain allows arbitrarily small
nonzero off-diagonal coefficients; the stronger domain excludes those tiny
coefficients. Bounds are proved at the computed operands of every round. -/
namespace PortableTriangular.Domain
open NumericalAdapters NumericalAdapters.Error
open scoped BigOperators
noncomputable section

structure Inputs (A : Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ) : Prop where
  lower : A 1 0 = 0
  diagonal : ∀ i, 1 ≤ A i i ∧ A i i ≤ 2
  rhs : ∀ i, 1 ≤ b i ∧ b i ≤ 2
  offDiagonal : -(1/4 : ℝ) ≤ A 0 1 ∧ A 0 1 ≤ 0

def Box (z : ℝ) : Prop := |z| ≤ 8

def Strong (z : ℝ) : Prop := Box z ∧ (z = 0 ∨ (1/256 : ℝ) ≤ |z|)

structure Rounding (round : ℝ → ℝ) (u eta : ℝ) : Prop where
  zero : round 0 = 0
  u_nonneg : 0 ≤ u
  eta_nonneg : 0 ≤ eta
  u_cap : u ≤ 1/1000
  eta_cap : eta ≤ 1/1000
  law : ∀ z, Box z → MixedError u eta z (round z)

theorem Rounding.close {round : ℝ → ℝ} {u eta : ℝ} (r : Rounding round u eta)
    {z : ℝ} (hz : Box z) : |round z-z| ≤ (1/100 : ℝ) := by
  have he := r.law z hz
  have hmul := mul_le_mul r.u_cap hz (abs_nonneg z) (by norm_num : (0:ℝ) ≤ 1/1000)
  dsimp [MixedError] at he
  dsimp [Box] at hz
  linarith [r.eta_cap]

/-- The numerator and quotient bounds used by both rows. -/
theorem scalar_bounds {round : ℝ → ℝ} {u eta z d : ℝ} (r : Rounding round u eta)
    (hz : (98/100 : ℝ) ≤ z ∧ z ≤ 302/100) (hd : 1 ≤ d ∧ d ≤ 2) :
    ((9/10 : ℝ) ≤ round z ∧ round z ≤ 31/10) ∧
    ((2/5 : ℝ) ≤ round z/d ∧ round z/d ≤ 7/2) ∧
    ((1/4 : ℝ) ≤ round (round z/d) ∧ round (round z/d) ≤ 4) := by
  have hzbox : Box z := abs_le.mpr (by constructor <;> linarith)
  have he := abs_le.mp (r.close hzbox)
  have hs : (9/10 : ℝ) ≤ round z ∧ round z ≤ 31/10 := by constructor <;> linarith
  have dp : 0 < d := by linarith [hd.1]
  have hq : (2/5 : ℝ) ≤ round z/d ∧ round z/d ≤ 7/2 := by
    constructor
    · apply (le_div_iff₀ dp).mpr; nlinarith [hs.1,hd.2]
    · apply (div_le_iff₀ dp).mpr; nlinarith [hs.2,hd.1]
  have heq := abs_le.mp (r.close (abs_le.mpr (by constructor <;> linarith [hq.1,hq.2])))
  exact ⟨hs,hq,by constructor <;> linarith [hq.1,hq.2]⟩

def bottom (round : ℝ → ℝ) (A : Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ) : ℝ :=
  round (round (b 1)/A 1 1)

def product (round : ℝ → ℝ) (A : Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ) : ℝ :=
  round (A 0 1*bottom round A b)

def tailSum (round : ℝ → ℝ) (A : Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ) : ℝ :=
  round (product round A b)

theorem input_upper {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ} (h : Inputs A b) :
    ∀ i j, j.val < i.val → A i j = 0 := by
  intro i j hj
  fin_cases i <;> fin_cases j <;> simp_all [h.lower]

theorem bottom_bounds {round : ℝ → ℝ} {u eta : ℝ}
    {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (r : Rounding round u eta) (h : Inputs A b) :
    (1/4 : ℝ) ≤ bottom round A b ∧ bottom round A b ≤ 4 :=
  (scalar_bounds (z := b 1) r (by constructor <;> linarith [(h.rhs 1).1,(h.rhs 1).2]) (h.diagonal 1)).2.2

theorem tail_bounds {round : ℝ → ℝ} {u eta : ℝ}
    {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (r : Rounding round u eta) (h : Inputs A b) :
    (-1 : ℝ) ≤ A 0 1*bottom round A b ∧ A 0 1*bottom round A b ≤ 0 ∧
    (-101/100 : ℝ) ≤ product round A b ∧ product round A b ≤ 1/100 ∧
    (-102/100 : ℝ) ≤ tailSum round A b ∧ tailSum round A b ≤ 2/100 := by
  have hx := bottom_bounds r h
  have xc : 0 ≤ bottom round A b := by linarith [hx.1]
  have hl := mul_le_mul_of_nonneg_right h.offDiagonal.1 xc
  have hp : (-1 : ℝ) ≤ A 0 1*bottom round A b ∧ A 0 1*bottom round A b ≤ 0 := by
    constructor
    · nlinarith [hx.2]
    · exact mul_nonpos_of_nonpos_of_nonneg h.offDiagonal.2 xc
  have eprod := abs_le.mp (r.close (z := A 0 1*bottom round A b) (abs_le.mpr (by constructor <;> linarith [hp.1,hp.2])))
  have prod : (-101/100 : ℝ) ≤ product round A b ∧ product round A b ≤ 1/100 := by
    dsimp [product]; constructor <;> linarith [hp.1,hp.2]
  have esum := abs_le.mp (r.close (z := product round A b) (abs_le.mpr (by constructor <;> linarith [prod.1,prod.2])))
  refine ⟨hp.1,hp.2,prod.1,prod.2,?_⟩
  dsimp [tailSum]; constructor <;> linarith [prod.1,prod.2]

/-- Exact rounding inputs of this two-row schedule, including the rounded
product used as the input to the accumulator rounding. -/
structure Sites (P : ℝ → Prop) (round : ℝ → ℝ) (A : Fin 2 → Fin 2 → ℝ)
    (b : Fin 2 → ℝ) : Prop where
  zero : P 0
  bottomNumerator : P (b 1)
  bottomQuotient : P (round (b 1)/A 1 1)
  topProduct : P (A 0 1*bottom round A b)
  topAccumulator : P (product round A b)
  topNumerator : P (b 0-tailSum round A b)
  topQuotient : P (round (b 0-tailSum round A b)/A 0 0)

theorem row_one_guards {round : ℝ → ℝ} {P : ℝ → Prop}
    {A : Fin 2 → Fin 2 → ℝ} {b x : Fin 2 → ℝ}
    (rz : round 0 = 0) (p0 : P 0) (pb : P (b 1))
    (pq : P (round (b 1)/A 1 1)) (hd : A 1 1 ≠ 0) : RowGuards round P A b x 1 := by
  constructor
  · intro k hk
    interval_cases k <;> simp [entry,mask,DotAnalysis.roundedDot,rz,p0]
  · simpa [entry,mask,DotAnalysis.roundedDot,rz] using And.intro pb (And.intro hd pq)

theorem row_zero_guards {round : ℝ → ℝ} {P : ℝ → Prop}
    {A : Fin 2 → Fin 2 → ℝ} {b x : Fin 2 → ℝ}
    (rz : round 0 = 0) (hx : x 1 = bottom round A b) (s : Sites P round A b)
    (hd : A 0 0 ≠ 0) : RowGuards round P A b x 0 := by
  constructor
  · intro k hk
    interval_cases k
    · simp [entry,mask,DotAnalysis.roundedDot,rz,s.zero]
    · simpa [entry,mask,DotAnalysis.roundedDot,rz,hx,product] using
        And.intro s.topProduct s.topAccumulator
  · simpa [entry,mask,DotAnalysis.roundedDot,rz,hx,tailSum,product] using
      And.intro s.topNumerator (And.intro hd s.topQuotient)

theorem trace_one {round : ℝ → ℝ} {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (rz : round 0 = 0) : traceModel round A b 1 1 = bottom round A b := by
  simp [traceModel,trace,Schedule.recurrence,step,row,model,dot,entry,mask,rz,bottom]

theorem loop_guards_of_sites {round : ℝ → ℝ} {P : ℝ → Prop}
    {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (rz : round 0 = 0) (hd : ∀ i, A i i ≠ 0) (s : Sites P round A b) :
    LoopGuards round P A b := by
  intro k hk
  interval_cases k
  · exact row_one_guards rz s.zero s.bottomNumerator s.bottomQuotient (hd 1)
  · exact row_zero_guards rz (trace_one rz) s (hd 0)

theorem top_input_bounds {round : ℝ → ℝ} {u eta : ℝ}
    {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (r : Rounding round u eta) (h : Inputs A b) :
    (98/100 : ℝ) ≤ b 0-tailSum round A b ∧ b 0-tailSum round A b ≤ 302/100 := by
  have t := tail_bounds r h
  constructor <;> linarith [(h.rhs 0).1,(h.rhs 0).2,t.2.2.2.2.1,t.2.2.2.2.2]

theorem sites_box {round : ℝ → ℝ} {u eta : ℝ}
    {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (r : Rounding round u eta) (h : Inputs A b) : Sites Box round A b := by
  have low := scalar_bounds (z := b 1) r (by constructor <;> linarith [(h.rhs 1).1,(h.rhs 1).2]) (h.diagonal 1)
  have tail := tail_bounds r h
  have top := top_input_bounds r h
  have high := scalar_bounds r top (h.diagonal 0)
  constructor
  · norm_num [Box]
  · exact abs_le.mpr (by constructor <;> linarith [(h.rhs 1).1,(h.rhs 1).2])
  · exact abs_le.mpr (by constructor <;> linarith [low.2.1.1,low.2.1.2])
  · exact abs_le.mpr (by constructor <;> linarith [tail.1,tail.2.1])
  · exact abs_le.mpr (by constructor <;> linarith [tail.2.2.1,tail.2.2.2.1])
  · exact abs_le.mpr (by constructor <;> linarith [top.1,top.2])
  · exact abs_le.mpr (by constructor <;> linarith [high.2.1.1,high.2.1.2])

theorem mixed_guards {round : ℝ → ℝ} {u eta : ℝ}
    {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (r : Rounding round u eta) (h : Inputs A b) : LoopGuards round Box A b :=
  loop_guards_of_sites r.zero (fun i => ne_of_gt (by linarith [(h.diagonal i).1])) (sites_box r h)

theorem product_separated {round : ℝ → ℝ} {u eta : ℝ}
    {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (r : Rounding round u eta) (h : Inputs A b)
    (sep : A 0 1 = 0 ∨ A 0 1 ≤ -(1/16 : ℝ)) :
    (A 0 1*bottom round A b = 0 ∧ product round A b = 0) ∨
      (A 0 1*bottom round A b ≤ -(1/64 : ℝ) ∧ product round A b ≤ -(1/256 : ℝ)) := by
  rcases sep with hz | hc
  · left; simp [hz,product,r.zero]
  · right
    have hx := bottom_bounds r h
    have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ bottom round A b by linarith [hx.1])
    have hp : A 0 1*bottom round A b ≤ -(1/64 : ℝ) := by nlinarith [hx.1]
    have er := abs_le.mp (r.close (sites_box r h).topProduct)
    exact ⟨hp,by dsimp [product]; linarith [er.2]⟩

theorem sites_strong {round : ℝ → ℝ} {u eta : ℝ}
    {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (r : Rounding round u eta) (h : Inputs A b)
    (sep : A 0 1 = 0 ∨ A 0 1 ≤ -(1/16 : ℝ)) : Sites Strong round A b := by
  have boxes := sites_box r h
  have low := scalar_bounds (z := b 1) r
    (by constructor <;> linarith [(h.rhs 1).1,(h.rhs 1).2]) (h.diagonal 1)
  have top := top_input_bounds r h
  have high := scalar_bounds r top (h.diagonal 0)
  have separated := product_separated r h sep
  constructor
  · exact ⟨boxes.zero,Or.inl rfl⟩
  · refine ⟨boxes.bottomNumerator,Or.inr ?_⟩
    have ha := le_abs_self (b 1); linarith [(h.rhs 1).1]
  · refine ⟨boxes.bottomQuotient,Or.inr ?_⟩
    have ha := le_abs_self (round (b 1)/A 1 1); linarith [low.2.1.1]
  · refine ⟨boxes.topProduct,?_⟩
    rcases separated with hz | hs
    · exact Or.inl hz.1
    · right; have ha := neg_le_abs (A 0 1*bottom round A b); linarith [hs.1]
  · refine ⟨boxes.topAccumulator,?_⟩
    rcases separated with hz | hs
    · exact Or.inl hz.2
    · right; have ha := neg_le_abs (product round A b); linarith [hs.2]
  · refine ⟨boxes.topNumerator,Or.inr ?_⟩
    have ha := le_abs_self (b 0-tailSum round A b); linarith [top.1]
  · refine ⟨boxes.topQuotient,Or.inr ?_⟩
    have ha := le_abs_self (round (b 0-tailSum round A b)/A 0 0); linarith [high.2.1.1]

theorem relative_guards {round : ℝ → ℝ} {u eta : ℝ}
    {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (r : Rounding round u eta) (h : Inputs A b)
    (sep : A 0 1 = 0 ∨ A 0 1 ≤ -(1/16 : ℝ)) : LoopGuards round Strong A b :=
  loop_guards_of_sites r.zero (fun i => ne_of_gt (by linarith [(h.diagonal i).1])) (sites_strong r h sep)

theorem gamma_size {round : ℝ → ℝ} {u eta : ℝ} (r : Rounding round u eta) :
    (2*2+2 : ℕ)*u < 1 := by norm_num; linarith [r.u_cap]

/-- The weak input domain includes tiny nonzero products and retains all floors. -/
theorem bounded_mixed {round : ℝ → ℝ} {u eta : ℝ}
    {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (r : Rounding round u eta) (h : Inputs A b) :
    BackwardError (gamma u 6) (fun i => rowFloor u eta 2 (A i i)) A b (solveModel round A b) :=
  solve_mixed_backward r.u_nonneg r.eta_nonneg r.law A b (input_upper h) (mixed_guards r h) (gamma_size r)

/-- A separate stronger domain establishes the lower margins required by the
relative law. A mixed law alone is not used to claim the original relative budget. -/
theorem bounded_relative {round : ℝ → ℝ} {u eta : ℝ}
    {A : Fin 2 → Fin 2 → ℝ} {b : Fin 2 → ℝ}
    (r : Rounding round u eta) (h : Inputs A b)
    (sep : A 0 1 = 0 ∨ A 0 1 ≤ -(1/16 : ℝ))
    (relative : ∀ z, Strong z → RelativeError u z (round z)) :
    BackwardError (gamma u 6) (fun _ => 0) A b (solveModel round A b) :=
  solve_relative_backward r.u_nonneg relative A b (input_upper h) (relative_guards r h sep) (gamma_size r)

end
end PortableTriangular.Domain
