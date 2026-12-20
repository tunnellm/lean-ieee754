import NumericalAdapters.ReportedSchedule
import NumericalAdapters.StateUpdates

/-! Descending upper-triangular solve on raw words. In each row the dot is
zero-seeded and runs in increasing column order, then subtraction and division
consume the actual accumulator and pivot. A masked column can execute with the
explicit zero word or be skipped, according to the supplied schedule. -/
namespace NumericalAdapters.ReportedTriangular

inductive Stage where
  | product (column : ℕ)
  | accumulate (column : ℕ)
  | subtract
  | divide
  deriving DecidableEq

abbrev Site (n : ℕ) := Fin n × Stage

inductive Masking where
  | evaluateZero
  | skip
  deriving DecidableEq

def visits (masking : Masking) (row column : ℕ) : Prop :=
  masking = .evaluateZero ∨ row < column

instance (masking : Masking) (row column : ℕ) : Decidable (visits masking row column) :=
  inferInstanceAs (Decidable (masking = .evaluateZero ∨ row < column))

def entry {n : ℕ} {A : Type*} (zero : A) (x : Fin n → A) (j : ℕ) : A :=
  if h : j < n then x ⟨j, h⟩ else zero

def tail {n : ℕ} {A : Type*} (zero : A) (x : Fin n → A) (i : Fin n) (j : ℕ) : A :=
  if i.val < j then entry zero x j else zero

theorem tail_congr {n : ℕ} {A : Type*} (zero : A) {x y : Fin n → A} (i : Fin n)
    (h : ∀ j, i.val < j.val → x j = y j) : tail zero x i = tail zero y i := by
  funext j
  by_cases hj : j < n
  · by_cases hi : i.val < j
    · simp [tail, hi, entry, hj, h ⟨j, hj⟩ hi]
    · simp [tail, hi]
  · simp [tail, entry, hj]

variable {n : ℕ} {A : Type*}

def dotStep (masking : Masking) (op : Site n → A × A → A) (i : Fin n)
    (a b : ℕ → A) (j : ℕ) (s : A) : A :=
  if visits masking i.val j then op (i, .accumulate j) (s, op (i, .product j) (a j, b j))
  else s

def dot (masking : Masking) (op : Site n → A × A → A) (zero : A) (i : Fin n)
    (a b : ℕ → A) (k : ℕ) : A :=
  Schedule.recurrence (dotStep masking op i a b) zero k

def row (masking : Masking) (op : Site n → A × A → A) (zero : A)
    (a : Fin n → Fin n → A) (rhs pivot x : Fin n → A) (i : Fin n) : A :=
  let s := dot masking op zero i (entry zero (a i)) (tail zero x i) n
  op (i, .divide) (op (i, .subtract) (rhs i, s), pivot i)

def rowIndex (n k : ℕ) (h : k < n) : Fin n := ⟨n - 1 - k, by omega⟩

def step (work : (Fin n → A) → Fin n → A) (k : ℕ) (x : Fin n → A) : Fin n → A :=
  if h : k < n then
    let i := rowIndex n k h
    Function.update x i (work x i)
  else x

def values (masking : Masking) (op : Site n → A × A → A) (zero : A)
    (a : Fin n → Fin n → A) (rhs pivot : Fin n → A) (k : ℕ) : Fin n → A :=
  Schedule.recurrence (step (row masking op zero a rhs pivot)) (fun _ => zero) k

theorem stable_after (work : (Fin n → A) → Fin n → A) (initial : Fin n → A)
    (k : ℕ) (i : Fin n) (done : n-k ≤ i.val) :
    ∀ l, k ≤ l → Schedule.recurrence (step work) initial l i =
      Schedule.recurrence (step work) initial k i := by
  intro l hkl
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hkl ih =>
    rw [Schedule.recurrence, step, ← ih]
    split
    · apply Function.update_of_ne
      intro he
      have hv := congrArg Fin.val he
      dsimp [rowIndex] at hv
      omega
    · rfl

theorem completed_tail (masking : Masking) (op : Site n → A × A → A) (zero : A)
    (a : Fin n → Fin n → A) (rhs pivot : Fin n → A) (i : Fin n) :
    tail zero (values masking op zero a rhs pivot (n - 1 - i.val)) i =
      tail zero (values masking op zero a rhs pivot n) i := by
  apply tail_congr
  intro j hj
  exact (stable_after _ _ _ j (by omega) n (by omega)).symm

theorem completed_row (masking : Masking) (op : Site n → A × A → A) (zero : A)
    (a : Fin n → Fin n → A) (rhs pivot : Fin n → A) (i : Fin n) :
    values masking op zero a rhs pivot n i =
      row masking op zero a rhs pivot (values masking op zero a rhs pivot n) i := by
  let k := n - 1 - i.val
  have hk : k < n := by dsimp [k]; omega
  have hi : rowIndex n k hk = i := by apply Fin.ext; dsimp [rowIndex, k]; omega
  have kept := stable_after (row masking op zero a rhs pivot) (fun _ => zero) (k+1) i
    (by dsimp [k]; omega) n (by omega)
  change values masking op zero a rhs pivot n i = _ at kept
  rw [kept]
  simp [Schedule.recurrence, step, hk, hi, row]
  rw [show tail zero (Schedule.recurrence (step (row masking op zero a rhs pivot))
    (fun _ => zero) k) i = tail zero (values masking op zero a rhs pivot n) i from
    completed_tail masking op zero a rhs pivot i]

variable {W P : Type*} {decode : W → Option ℝ} {spec : Site n → SiteSpec (W × W) W}

abbrev Operations (decode : W → Option ℝ) (P : Type*) (spec : Site n → SiteSpec (W × W) W) :=
  ∀ s, { op : ReportedOp (W × W) W P decode // op.Refines (spec s) }

/-- A plan selects the executable operation and its reference predicates together. -/
def select {rules : Site n → Mode → SiteSpec (W × W) W}
    (supplier : ∀ s, ReportedOp.Supplier (W × W) W P decode (rules s))
    (plan : ModePlan (Site n)) (supported : ∀ s, (supplier s).supports (plan s)) :
    Operations decode P (fun s => rules s (plan s)) :=
  fun s => (supplier s).supply (plan s) (supported s)

structure Visit (n : ℕ) (W : Type*) where
  site : Site n
  operands : W × W
  word : W

def record (ops : Operations decode P spec) (site : Site n) (args : W × W) :
    ReportedSchedule (Visit n W) W :=
  let output := (ops site).val.run args
  let visit : Visit n W := ⟨site, args, output.1⟩
  ⟨Logged.emit visit output.1 output.2, [(visit, (spec site).raised args output.1)],
    (ops site).property.event visit args⟩

def raw (ops : Operations decode P spec) (site : Site n) (args : W × W) : W :=
  ((ops site).val.run args).1

def dotLog (ops : Operations decode P spec) (masking : Masking) (zero : W)
    (i : Fin n) (a b : ℕ → W) : ℕ → ReportedSchedule (Visit n W) W
  | 0 => .pure zero
  | j+1 => (dotLog ops masking zero i a b j).bind fun s =>
      if visits masking i.val j then
        (record ops (i, .product j) (a j, b j)).bind fun p =>
          record ops (i, .accumulate j) (s, p)
      else .pure s

def rowLog (ops : Operations decode P spec) (masking : Masking) (zero : W)
    (a : Fin n → Fin n → W) (rhs pivot x : Fin n → W) (i : Fin n) :
    ReportedSchedule (Visit n W) W :=
  (dotLog ops masking zero i (entry zero (a i)) (tail zero x i) n).bind fun s =>
    (record ops (i, .subtract) (rhs i, s)).bind fun t =>
      record ops (i, .divide) (t, pivot i)

def run (ops : Operations decode P spec) (masking : Masking) (zero : W)
    (a : Fin n → Fin n → W) (rhs pivot : Fin n → W) :
    ℕ → ReportedSchedule (Visit n W) (Fin n → W)
  | 0 => .pure (fun _ => zero)
  | k+1 => (run ops masking zero a rhs pivot k).bind fun x =>
      if h : k < n then
        let i := rowIndex n k h
        (rowLog ops masking zero a rhs pivot x i).bind fun w => .pure (Function.update x i w)
      else .pure x

private theorem dot_word (ops : Operations decode P spec) (masking : Masking) (zero : W)
    (i : Fin n) (a b : ℕ → W) (k : ℕ) :
    (dotLog ops masking zero i a b k).log.value = dot masking (raw ops) zero i a b k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [dotLog, dot, Schedule.recurrence, dotStep, ReportedSchedule.bind, Logged.bind,
      SiteComposition.Recorded.andThen] at *
    rw [ih]
    split <;> rfl

theorem row_word (ops : Operations decode P spec) (masking : Masking) (zero : W)
    (a : Fin n → Fin n → W) (rhs pivot x : Fin n → W) (i : Fin n) :
    (rowLog ops masking zero a rhs pivot x i).log.value = row masking (raw ops) zero a rhs pivot x i := by
  simp only [rowLog, ReportedSchedule.bind, Logged.bind, SiteComposition.Recorded.andThen,
    dot_word, row]
  rfl

theorem words (ops : Operations decode P spec) (masking : Masking) (zero : W)
    (a : Fin n → Fin n → W) (rhs pivot : Fin n → W) (k : ℕ) :
    (run ops masking zero a rhs pivot k).log.value = values masking (raw ops) zero a rhs pivot k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, values, Schedule.recurrence, step, ReportedSchedule.bind, Logged.bind,
      SiteComposition.Recorded.andThen] at *
    rw [ih]
    split
    · simp only [← row_word ops]
      rfl
    · rfl

def dotSites (masking : Masking) (i : Fin n) (k : ℕ) : List (Site n) :=
  (List.range k).flatMap fun j =>
    if visits masking i.val j then [(i, .product j), (i, .accumulate j)] else []

def rowSites (masking : Masking) (i : Fin n) : List (Site n) :=
  dotSites masking i n ++ [(i, .subtract), (i, .divide)]

private theorem dot_order (ops : Operations decode P spec) (masking : Masking) (zero : W)
    (i : Fin n) (a b : ℕ → W) (k : ℕ) :
    (dotLog ops masking zero i a b k).log.sites.map (fun e => e.site.site) = dotSites masking i k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [dotLog, ReportedSchedule.bind, Logged.bind, SiteComposition.Recorded.andThen,
      List.map_append, ih, dotSites, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    split <;> rfl

theorem row_order (ops : Operations decode P spec) (masking : Masking) (zero : W)
    (a : Fin n → Fin n → W) (rhs pivot x : Fin n → W) (i : Fin n) :
    (rowLog ops masking zero a rhs pivot x i).log.sites.map (fun e => e.site.site) = rowSites masking i := by
  simp only [rowLog, ReportedSchedule.bind, Logged.bind, SiteComposition.Recorded.andThen,
    List.map_append, dot_order, rowSites]
  rfl

def sites (masking : Masking) (n k : ℕ) : List (Site n) :=
  (List.range k).flatMap fun l => if h : l < n then rowSites masking (rowIndex n l h) else []

theorem order (ops : Operations decode P spec) (masking : Masking) (zero : W)
    (a : Fin n → Fin n → W) (rhs pivot : Fin n → W) (k : ℕ) :
    (run ops masking zero a rhs pivot k).log.sites.map (fun e => e.site.site) = sites masking n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, ReportedSchedule.bind, Logged.bind, SiteComposition.Recorded.andThen,
      List.map_append, ih, sites, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    split
    · simp only [ReportedSchedule.pure, Logged.pure, List.append_nil, row_order]
    · rfl

private def Records (spec : Site n → SiteSpec (W × W) W) {B : Type*}
    (r : ReportedSchedule (Visit n W) B) : Prop :=
  r.expected = r.log.sites.map (fun e => (e.site, (spec e.site.site).raised e.site.operands e.site.word)) ∧
    ∀ e ∈ r.log.sites, (spec e.site.site).result e.site.operands e.site.word

private theorem Records.pure {B : Type*} (w : B) : Records spec (.pure w) :=
  ⟨rfl, by simp [ReportedSchedule.pure, Logged.pure]⟩

private theorem Records.bind {B C : Type*} {r : ReportedSchedule (Visit n W) B}
    {f : B → ReportedSchedule (Visit n W) C} (h : Records spec r) (hc : Records spec (f r.log.value)) :
    Records spec (r.bind f) :=
  ⟨by simp only [ReportedSchedule.bind, Logged.bind, SiteComposition.Recorded.andThen,
      List.map_append, h.1, hc.1],
    fun _ he => (List.mem_append.mp he).elim (h.2 _) (hc.2 _)⟩

private theorem recorded (ops : Operations decode P spec) (masking : Masking) (zero : W)
    (a : Fin n → Fin n → W) (rhs pivot : Fin n → W) (k : ℕ) :
    Records spec (run ops masking zero a rhs pivot k) := by
  have recordGood (s : Site n) (args : W × W) : Records spec (record ops s args) := by
    refine ⟨rfl, ?_⟩
    intro e he
    simp only [record, Logged.emit, List.mem_singleton] at he
    subst e
    exact (ops s).property.word args
  have dotGood (i : Fin n) (a b : ℕ → W) (l : ℕ) : Records spec (dotLog ops masking zero i a b l) := by
    induction l with
    | zero => exact Records.pure _
    | succ j ih =>
      rw [dotLog]
      apply Records.bind ih
      split
      · exact Records.bind (recordGood _ _) (recordGood _ _)
      · exact Records.pure _
  induction k with
  | zero => exact Records.pure _
  | succ k ih =>
    rw [run]
    apply Records.bind ih
    dsimp only
    split
    · apply Records.bind _ (Records.pure _)
      exact Records.bind (dotGood _ _ _ _) (Records.bind (recordGood _ _) (recordGood _ _))
    · exact Records.pure _

/-- The local report is equivalent to the reference predicate at each actual
operand/result triple. Sticky state includes the caller's incoming flags. -/
theorem reports (ops : Operations decode P spec) (masking : Masking) (zero : W)
    (a : Fin n → Fin n → W) (rhs pivot : Fin n → W) (k : ℕ) (initial : FlagSet) :
    let r := run ops masking zero a rhs pivot k
    (∀ e ∈ r.log.sites, (spec e.site.site).result e.site.operands e.site.word ∧
      ∀ f, e.raised f = true ↔ (spec e.site.site).raised e.site.operands e.site.word f) ∧
    Reports (some (Logged.finish initial r.log)) (fun f => initial f = true ∨
      ∃ e ∈ r.log.sites, (spec e.site.site).raised e.site.operands e.site.word f) := by
  let r := run ops masking zero a rhs pivot k
  obtain ⟨hexpected, hw⟩ := recorded ops masking zero a rhs pivot k
  have hv := r.valid
  change r.expected = _ at hexpected
  rw [hexpected] at hv
  refine ⟨fun e he => ⟨hw e he, ?_⟩, ⟨_, rfl, fun f => ?_⟩⟩
  · unfold Logged.ReportsTrace at hv
    rw [List.forall₂_map_right_iff, List.forall₂_same] at hv
    exact (hv e he).2
  · rw [hv.finish initial f]
    apply or_congr_right
    constructor
    · rintro ⟨s, hs, hp⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
      exact ⟨e, he, hp⟩
    · rintro ⟨e, he, hp⟩
      exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, hp⟩

/-- The stored word for each component and the sticky flags of the entire
solve. Finite projection is an explicit use of the supplied reader. -/
def outcome (r : ReportedSchedule (Visit n W) (Fin n → W))
    (reader : Observation.Reader W P decode) (initial : FlagSet) (i : Fin n) : Outcome W P :=
  ⟨r.log.value i, reader.read (r.log.value i), some (Logged.finish initial r.log)⟩

theorem outcome_finite (r : ReportedSchedule (Visit n W) (Fin n → W))
    (reader : Observation.Reader W P decode) (initial : FlagSet) (i : Fin n) :
    (outcome r reader initial i).finiteOnly = decode (r.log.value i) :=
  reader.agrees _

end NumericalAdapters.ReportedTriangular
