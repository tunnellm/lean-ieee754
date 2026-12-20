import NumericalAdapters.Rich
import NumericalAdapters.ReductionTreeBase

/-! Lift relations on raw states through ordered schedules. Matching logs
require the same sites and the same local reports, including repetitions. -/
namespace NumericalAdapters.Logged

variable {ι A B C D X : Type*}

structure Match (R : A → B → Prop) (a : Logged ι A) (b : Logged ι B) : Prop where
  value : R a.value b.value
  sites : a.sites = b.sites

variable {R : A → B → Prop} {T : C → D → Prop} {a : Logged ι A} {b : Logged ι B}

theorem Match.bind {f : A → Logged ι C} {g : B → Logged ι D} (h : Match R a b)
    (k : ∀ x y, R x y → Match T (f x) (g y)) :
    Match T (Logged.bind a f) (Logged.bind b g) := by
  have hk := k _ _ h.value
  exact ⟨hk.value, congrArg₂ List.append h.sites hk.sites⟩

theorem Match.branch {c d : Logged ι Bool} (h : Match Eq c d)
    {u v : Unit → Logged ι A} {s t : Unit → Logged ι B}
    (hy : c.value = true → Match R (u ()) (s ()))
    (hn : c.value = false → Match R (v ()) (t ())) :
    Match R (Logged.branch c u v) (Logged.branch d s t) := by
  have hk : Match R (if c.value then u () else v ()) (if d.value then s () else t ()) := by
    rw [← h.value]
    cases e : c.value
    · exact hn e
    · exact hy e
  exact ⟨hk.value, congrArg₂ List.append h.sites hk.sites⟩

def fold (step : A → X → Logged ι A) (init : Logged ι A) (xs : List X) : Logged ι A :=
  xs.foldl (fun r x => bind r (fun z => step z x)) init

theorem Match.fold {f : A → X → Logged ι A} {g : B → X → Logged ι B}
    (h : Match R a b) (k : ∀ x y, R x y → ∀ z, Match R (f x z) (g y z)) (xs : List X) :
    Match R (Logged.fold f a xs) (Logged.fold g b xs) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons z zs ih => exact ih (h.bind fun x y hr => k x y hr z)

theorem fold_value (step : A → X → Logged ι A) (init : Logged ι A) (xs : List X) :
    (fold step init xs).value = xs.foldl (fun a x => (step a x).value) init.value := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => exact ih (bind init (fun z => step z x))

def tree (zero : Logged ι A) (input : ℕ → Logged ι A)
    (add : A → A → Logged ι A) : FP.ReductionTree → Logged ι A
  | .zero => zero
  | .input i => input i
  | .add l r => bind (tree zero input add l) fun x =>
      bind (tree zero input add r) fun y => add x y

theorem Match.tree {f : A → A → Logged ι A} {g : B → B → Logged ι B}
    {x : ℕ → Logged ι A} {y : ℕ → Logged ι B} (h : Match R a b)
    (hi : ∀ i, Match R (x i) (y i))
    (k : ∀ u v, R u v → ∀ w z, R w z → Match R (f u w) (g v z)) (t : FP.ReductionTree) :
    Match R (Logged.tree a x f t) (Logged.tree b y g t) := by
  induction t with
  | zero => exact h
  | input i => exact hi i
  | add l r hl hr =>
    exact hl.bind fun u v huv => hr.bind fun w z hwz => k u v huv w z hwz

theorem Match.flags (h : Match R a b) (initial : FlagSet) :
    finish initial a = finish initial b := by
  exact congrArg (fun es : List (FlagEvent ι) =>
    initial.union (fun f => es.any (fun e => e.raised f))) h.sites

variable {P : Type*} {da : A → Option ℝ} {db : B → Option ℝ}

theorem Match.observe (h : Match R a b) (ra : Observation.Reader A P da)
    (rb : Observation.Reader B P db) (initial : FlagSet)
    (hr : ∀ x y, R x y → ra.read x = rb.read y) :
    (Logged.observe a ra initial).observed = (Logged.observe b rb initial).observed ∧
    (Logged.observe a ra initial).flags = (Logged.observe b rb initial).flags :=
  ⟨hr _ _ h.value, congrArg some (h.flags initial)⟩

theorem Match.finite (h : Match R a b) (ra : Observation.Reader A P da)
    (initial : FlagSet) (hp : ∀ x y, R x y → da x = db y)
    {v : ℝ} (hv : db b.value = some v) :
    (Logged.observe a ra initial).finiteOnly = some v :=
  (observe_finite _ _ _).trans ((hp _ _ h.value).trans hv)

end NumericalAdapters.Logged
