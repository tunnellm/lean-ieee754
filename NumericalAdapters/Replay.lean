import NumericalAdapters.StateUpdates

/-! Replay a supplied finite derivation using local operation, decision and return
providers. The witness fixes visited labels/branches; actual stored comparisons
are checked. This does not identify a witness with a separately chosen source
execution or impose a particular factorization tree. -/
namespace NumericalAdapters.Replay
open scoped Classical
universe u v w z

/-- Mathematical states and branches of one supplied finite execution. Labels
may carry pivot indices, block dimensions, or other source-specific witnesses. -/
inductive Derivation {V : Type u} {L : Type v} {B : Type w} {T : Type z} (next : L → V → V)
    (operationGuard : L → V → Prop) (predicate : B → V → Prop)
    (decisionGuard : B → V → Prop) (finishGuard : T → V → Prop) : V → V → T → Type (max u v w z)
  | halt (s : V) (tag : T) (hg : finishGuard tag s) :
      Derivation next operationGuard predicate decisionGuard finishGuard s s tag
  | advance {s final : V} {tag : T} (label : L) (hg : operationGuard label s)
      (tail : Derivation next operationGuard predicate decisionGuard finishGuard (next label s) final tag) :
      Derivation next operationGuard predicate decisionGuard finishGuard s final tag
  | branch {s final : V} {tag : T} (label : B) (taken : Bool)
      (hg : decisionGuard label s) (choice : predicate label s ↔ taken = true)
      (tail : Derivation next operationGuard predicate decisionGuard finishGuard s final tag) :
      Derivation next operationGuard predicate decisionGuard finishGuard s final tag

structure Execution (W B O : Type*) where
  states : List W
  branches : List (B × Bool)
  output : O

variable {V L B T W O : Type*} {next : L → V → V} {operationGuard : L → V → Prop}
  {predicate : B → V → Prop} {decisionGuard : B → V → Prop} {finishGuard : T → V → Prop}

/-- Native return/state log. Wrong or unordered branch choices fail explicitly. -/
def replay (run : L → W → W) (probe : B → W → Option Bool) (emit : T → W → O)
    {s final : V} {tag : T}
    (witness : Derivation next operationGuard predicate decisionGuard finishGuard s final tag)
    (a : W) : Option (Execution W B O) := match witness with
  | .halt _ tag _ => some ⟨[a],[],emit tag a⟩
  | .advance label _ tail =>
      (replay run probe emit tail (run label a)).map (fun e => {e with states := a::e.states})
  | .branch label taken _ _ tail =>
      (probe label a).bind (fun actual => if actual=taken then
        (replay run probe emit tail a).map (fun e => {e with branches := (label,taken)::e.branches})
        else none)

def states {s final : V} {tag : T}
    (witness : Derivation next operationGuard predicate decisionGuard finishGuard s final tag) : List V :=
  match witness with
  | .halt _ _ _ => [s]
  | .advance _ _ tail => s::states tail
  | .branch _ _ _ _ tail => states tail

def branches {s final : V} {tag : T}
    (witness : Derivation next operationGuard predicate decisionGuard finishGuard s final tag) : List (B × Bool) :=
  match witness with
  | .halt _ _ _ => []
  | .advance _ _ tail => branches tail
  | .branch label taken _ _ tail => (label,taken)::branches tail

/-- Representation of every visited stored state and the returned output follows
from local rules. No final-output correspondence is a premise. -/
theorem realizes {Y : Type*} {rep : W → V → Prop} {outRep : O → Y → Prop}
    {run : L → W → W} {probe : B → W → Option Bool} {emit : T → W → O}
    {result : T → V → Y}
    (operations : ∀ label, Schedule.RefinesOn rep rep (run label) (next label) (operationGuard label))
    (decisions : ∀ label, Decisions.On rep (probe label) (predicate label) (decisionGuard label))
    (returns : ∀ tag, Schedule.RefinesOn rep outRep (emit tag) (result tag) (finishGuard tag))
    {s final : V} {tag : T}
    (witness : Derivation next operationGuard predicate decisionGuard finishGuard s final tag)
    {a : W} (initial : rep a s) :
    ∃ e, replay run probe emit witness a = some e ∧
      List.Forall₂ rep e.states (states witness) ∧ e.branches = branches witness ∧
      outRep e.output (result tag final) := by
  induction witness generalizing a with
  | halt s tag hg =>
    exact ⟨⟨[a],[],emit tag a⟩,rfl,.cons initial .nil,rfl,returns tag a s initial hg⟩
  | @advance s final tag label hg tail ih =>
    obtain ⟨e,he,hs,hb,ho⟩ := ih (operations label a s initial hg)
    refine ⟨{e with states := a::e.states},?_,.cons initial hs,hb,ho⟩
    simp only [replay,he,Option.map_some]
  | @branch s final tag label taken hg choice tail ih =>
    have ht : decide (predicate label s) = taken := by cases taken <;> simp_all
    have hp := (decisions label).value a s initial hg
    rw [ht] at hp
    obtain ⟨e,he,hs,hb,ho⟩ := ih initial
    refine ⟨{e with branches := (label,taken)::e.branches},?_,hs,?_,ho⟩
    · simp only [replay,hp,Option.bind_some,ite_true,he,Option.map_some]
    · simp only [branches,hb]

end NumericalAdapters.Replay
