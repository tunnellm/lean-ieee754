import NumericalAdapters.SequentialDot

/-! Two-level dot. There are q+1 blocks, each of width b. Both folds start
with their first term. Width zero still visits all q outer additions. -/
namespace NumericalAdapters.BlockDot

def inner {α : Type} (zero : α) (add mul : α → α → α) (b : ℕ) (x y : Fin b → α) : α :=
  Reduction.sequentialDot zero add mul b x y

def execute {α : Type} (zero : α) (add mul : α → α → α) (q b : ℕ)
    (x y : Fin (q+1) → Fin b → α) : α :=
  Fin.foldl q (fun acc r => add acc (inner zero add mul b (x r.succ) (y r.succ)))
    (inner zero add mul b (x 0) (y 0))

def OuterGuards (model : ScalarModel) (guards : ScalarGuards) (q b : ℕ)
    (x y : Fin (q+1) → Fin b → ℝ) : Prop :=
  FoldGuards (fun (acc : ℝ) (r : Fin q) => model.add acc (inner 0 model.add model.mul b (x r.succ) (y r.succ)))
    (fun acc r => guards.add acc (inner 0 model.add model.mul b (x r.succ) (y r.succ)))
    (inner 0 model.add model.mul b (x 0) (y 0)) (List.finRange q)

theorem decoded_execution {α : Type} {exec : ScalarExecution α} (model : ScalarModel) (guards : ScalarGuards)
    (hr : RealizesOn exec model guards) (zero : α) (hz : exec.decode zero=some 0)
    (q b : ℕ) (cs ds : Fin (q+1) → Fin b → α) (x y : Fin (q+1) → Fin b → ℝ)
    (hx : ∀ r i,exec.decode (cs r i)=some (x r i)) (hy : ∀ r i,exec.decode (ds r i)=some (y r i))
    (hi : ∀ r,Reduction.DotGuards model guards b (x r) (y r))
    (hg : OuterGuards model guards q b x y) :
    exec.decode (execute zero exec.add exec.mul q b cs ds)=some (execute 0 model.add model.mul q b x y) := by
  have hp : ∀ r,exec.decode (inner zero exec.add exec.mul b (cs r) (ds r))=
      some (inner 0 model.add model.mul b (x r) (y r)) :=
    fun r => Reduction.sequentialDot_transfer hr hz b (cs r) (ds r) (x r) (y r) (hx r) (hy r) (hi r)
  exact Schedule.finFold_transfer (rep := fun a s => exec.decode a=some s)
    (fun a s i ha hs => hr.add _ _ _ _ ha (hp i.succ) hs) (hp 0) hg

end NumericalAdapters.BlockDot
