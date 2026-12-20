import NumericalAdapters.Casts
import NumericalAdapters.Fold

/-! A left fold with a conversion before each addition and one final conversion.
All three storage types may differ. Every guard refers to a visited site. -/
noncomputable section
namespace NumericalAdapters.MixedSum
open Providers Profiles Error

variable {A B C : Type*} {da : A → Option ℝ} {db : B → Option ℝ} {dc : C → Option ℝ}
    (input : Cast da db) (add : Binary db) (output : Cast db dc)

def step (s x : ℝ) : ℝ := add.model (s, input.model x)

def site (s x : ℝ) : Prop := input.guard x ∧ add.guard (s, input.model x)

def accumulate (seed : B) (xs : List A) : B :=
  xs.foldl (fun s a => add.run (s, input.run a)) seed

theorem transfer {seed : B} {s : ℝ} {xs : List A} {ys : List ℝ}
    (hs : db seed = some s) (hx : ListRep da xs ys)
    (hg : FoldGuards (step input add) (site input add) s ys) :
    db (accumulate input add seed xs) = some (ys.foldl (step input add) s) := by
  apply foldl_transfer (rep := ScalarRep db) (inputRep := ScalarRep da)
    (execute := fun b a => add.run (b, input.run a)) _ hx hs hg
  intro b r a x hb ha g
  exact add.realizes _ (r, input.model x) ⟨hb, input.realizes _ _ ha g.1⟩ g.2

/-- Propagate a running absolute budget along the exact prefixes.
The two additive floors account for conversion and addition separately. -/
def budget (u e v f : ℝ) (s E : ℝ) : List ℝ → ℝ
  | [] => E
  | x :: xs => budget u e v f (s+x) ((1+v)*(E + (u*|x|+e)) + v*|s+x| + f) xs

variable {u e v f : ℝ}
    (hi : MixedProfile id input.model input.guard (fun _ => u) (fun _ => e))
    (ha : MixedProfile Spec.add add.model add.guard (fun _ => v) (fun _ => f))
    (hv : 0 ≤ v)

include hi ha hv in
theorem bound {r s E : ℝ} {ys : List ℝ} (hs : |r-s| ≤ E)
    (hg : FoldGuards (step input add) (site input add) r ys) :
    |ys.foldl (step input add) r - (s + ys.sum)| ≤ budget u e v f s E ys := by
  induction ys generalizing r s E with
  | nil => simpa [budget] using hs
  | cons x xs ih =>
    rw [List.sum_cons, ← add_assoc, List.foldl_cons, budget]
    exact ih (MixedError.add (b := x) (b' := input.model x) hv hs
      (hi.bound x hg.1.1) (ha.bound (r, input.model x) hg.1.2)) hg.2

include hi ha hv in
theorem mixed {w g : ℝ} (hw : 0 ≤ w)
    (ho : MixedProfile id output.model output.guard (fun _ => w) (fun _ => g))
    {zero : B} {xs : List A} {ys : List ℝ}
    (hz : db zero = some 0) (hx : ListRep da xs ys)
    (hg : FoldGuards (step input add) (site input add) 0 ys)
    (go : output.guard (ys.foldl (step input add) 0)) :
    ∃ z, dc (output.run (accumulate input add zero xs)) = some z ∧
      MixedError w ((1+w)*budget u e v f 0 0 ys + g) ys.sum z := by
  have h : MixedError 0 (budget u e v f 0 0 ys) ys.sum (ys.foldl (step input add) 0) := by
    simpa [MixedError] using bound input add hi ha hv
      (s := 0) (E := 0) (by simp) hg
  simpa using (Casts.ofProvider output).finish hw ho (transfer input add hz hx hg) go h

end NumericalAdapters.MixedSum
