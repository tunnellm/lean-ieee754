import NumericalAdapters.Rich

/-! Numerical equality requires two finite values. Word and flag comparison
are independent. A missing report supplies no equality of flags. -/
namespace NumericalAdapters.Outcome
variable {W V P Q : Type*}

def Numerical (a : Outcome W P) (b : Outcome V Q) :=
  ∃ x, a.finiteOnly = some x ∧ b.finiteOnly = some x

def Bitwise {B : Type*} (left : Observation.Encoding W B) (right : Observation.Encoding V B)
    (a : Outcome W P) (b : Outcome V Q) := left.encode a.word = right.encode b.word

def SameFlags (a : Outcome W P) (b : Outcome V Q) :=
  ∃ f, a.flags = some f ∧ b.flags = some f

/-- State which raw relation and which payload comparison are permitted
at the boundary between two suppliers. -/
structure Agreement (R : W → V → Prop) (payload : P → Q)
    (a : Outcome W P) (b : Outcome V Q) : Prop where
  words : R a.word b.word
  view : a.observed.mapPayload payload = b.observed
  report : SameFlags a b

variable {R : W → V → Prop} {payload : P → Q} {a : Outcome W P} {b : Outcome V Q}

theorem Agreement.numerical (h : Agreement R payload a b) {x : ℝ}
    (hx : a.finiteOnly = some x) : Numerical a b := by
  refine ⟨x,hx,?_⟩
  rw [finiteOnly, ← h.view, Observation.map_toReal]
  exact hx

theorem Agreement.bits {B : Type*} {left : Observation.Encoding W B} {right : Observation.Encoding V B}
    (h : Agreement R payload a b) (hr : ∀ x y, R x y → left.encode x = right.encode y) :
    Bitwise left right a b := hr _ _ h.words

theorem Agreement.resume {U T A C : Type*} {du : U → Option ℝ} {dt : T → Option ℝ}
    (h : Agreement R payload a b) (f : RichOp W U A du) (g : RichOp V T C dt)
    {S : U → T → Prop} {policy : A → C}
    (next : ∀ x y, R x y → Agreement S policy (f.apply x) (g.apply y)) :
    Agreement S policy (f.resume a) (g.resume b) := by
  have hk := next _ _ h.words
  refine ⟨hk.words,hk.view,?_⟩
  obtain ⟨i,ha,hb⟩ := h.report
  obtain ⟨j,hf,hg⟩ := hk.report
  refine ⟨FlagSet.union i j, ?_, ?_⟩ <;> simp only [RichOp.resume,ha,hb,hf,hg] <;> rfl

end NumericalAdapters.Outcome
