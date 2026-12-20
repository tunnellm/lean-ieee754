import NumericalAdapters.SiteComposition

noncomputable section
namespace NumericalAdapters.SiteCompositionTests
open Providers SiteComposition

inductive Site where
  | squareX | squareY | sum | root | divideX | divideY | product | add | fused
  deriving DecidableEq

/-- The stored root is shared by the two divisions. -/
def normPair {F : Type*} (mul add div : F × F → F) (sqrt : F → F)
    (a : F × F) : Recorded Site (F × F) :=
  (Recorded.call .squareX mul (a.1,a.1)).andThen fun xx =>
  (Recorded.call .squareY mul (a.2,a.2)).andThen fun yy =>
  (Recorded.call .sum add (xx,yy)).andThen fun sum =>
  (Recorded.call .root sqrt sum).andThen fun root =>
  (Recorded.call .divideX div (a.1,root)).andThen fun x =>
  (Recorded.call .divideY div (a.2,root)).map fun y => (x,y)

def guards {F : Type*} {decode : F → Option ℝ}
    (mul add div : Binary decode) (sqrt : Unary decode) (x : ℝ × ℝ) : Prop :=
  let xx := mul.model (x.1,x.1)
  let yy := mul.model (x.2,x.2)
  let sum := add.model (xx,yy)
  let root := sqrt.model sum
  mul.guard (x.1,x.1) ∧ mul.guard (x.2,x.2) ∧ add.guard (xx,yy) ∧
    sqrt.guard sum ∧ div.guard (x.1,root) ∧ div.guard (x.2,root)

def audit {F : Type*} {decode : F → Option ℝ}
    (mul add div : Binary decode) (sqrt : Unary decode)
    (em ea ed : ℝ × ℝ → ℝ → ℝ → Prop) (es : ℝ → ℝ → ℝ → Prop)
    (x : ℝ × ℝ) : Prop :=
  let xx := mul.model (x.1,x.1)
  let yy := mul.model (x.2,x.2)
  let sum := add.model (xx,yy)
  let root := sqrt.model sum
  em (x.1,x.1) (x.1*x.1) xx ∧ em (x.2,x.2) (x.2*x.2) yy ∧
    ea (xx,yy) (xx+yy) sum ∧ es sum (Real.sqrt sum) root ∧
    ed (x.1,root) (x.1/root) (div.model (x.1,root)) ∧
    ed (x.2,root) (x.2/root) (div.model (x.2,root))

/-- Execution transfer preserves all six local error predicates and their inputs.
Those predicates may carry relative, mixed, exact or correlated witnesses. -/
theorem normPair_transfer {F : Type*} {decode : F → Option ℝ}
    (mul add div : Binary decode) (sqrt : Unary decode)
    (em ea ed : ℝ × ℝ → ℝ → ℝ → Prop) (es : ℝ → ℝ → ℝ → Prop)
    (hm : OperationErrorOn Spec.mul mul.model mul.guard em)
    (ha : OperationErrorOn Spec.add add.model add.guard ea)
    (hd : OperationErrorOn Spec.div div.model div.guard ed)
    (hs : OperationErrorOn Spec.sqrt sqrt.model sqrt.guard es)
    {a : F × F} {x : ℝ × ℝ} (hr : PairRep decode a x)
    (hg : guards mul add div sqrt x) :
    PairRep decode (normPair mul.run add.run div.run sqrt.run a).value
      (normPair mul.model add.model div.model sqrt.model x).value ∧
    (normPair mul.run add.run div.run sqrt.run a).sites =
      [.squareX,.squareY,.sum,.root,.divideX,.divideY] ∧
    audit mul add div sqrt em ea ed es x := by
  rcases hg with ⟨gxx,gyy,gsum,groot,gx,gy⟩
  have hxx := mul.realizes (a.1,a.1) (x.1,x.1) ⟨hr.1,hr.1⟩ gxx
  have hyy := mul.realizes (a.2,a.2) (x.2,x.2) ⟨hr.2,hr.2⟩ gyy
  have hsum := add.realizes (mul.run (a.1,a.1),mul.run (a.2,a.2)) _ ⟨hxx,hyy⟩ gsum
  have hroot := sqrt.realizes _ _ hsum groot
  have hx := div.realizes (a.1,sqrt.run (add.run
    (mul.run (a.1,a.1),mul.run (a.2,a.2))))
    (x.1,sqrt.model (add.model (mul.model (x.1,x.1),mul.model (x.2,x.2))))
    ⟨hr.1,hroot⟩ gx
  have hy := div.realizes (a.2,sqrt.run (add.run
    (mul.run (a.1,a.1),mul.run (a.2,a.2))))
    (x.2,sqrt.model (add.model (mul.model (x.1,x.1),mul.model (x.2,x.2))))
    ⟨hr.2,hroot⟩ gy
  exact ⟨⟨hx,hy⟩,rfl,hm.bound _ gxx,hm.bound _ gyy,ha.bound _ gsum,
    hs.bound _ groot,hd.bound _ gx,hd.bound _ gy⟩

theorem normPair_count {F : Type*} (mul add div : F × F → F) (sqrt : F → F)
    (a : F × F) : (normPair mul add div sqrt a).sites.length = 6 := rfl

/-- Two independent schedules, with no claim that their rounded values agree. -/
theorem fused_vs_separate {F : Type*} (mul add : F × F → F)
    (fma : F × F × F → F) (a b c : F) :
    (Recorded.call Site.fused fma (a,b,c)).sites.length = 1 ∧
    ((Recorded.call Site.product mul (a,b)).andThen
      (fun p => Recorded.call Site.add add (p,c))).sites.length = 2 := ⟨rfl,rfl⟩

end NumericalAdapters.SiteCompositionTests

/-- info: 'NumericalAdapters.SiteComposition.share_transfer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.SiteComposition.share_transfer

/-- info: 'NumericalAdapters.SiteCompositionTests.normPair_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.SiteCompositionTests.normPair_transfer
