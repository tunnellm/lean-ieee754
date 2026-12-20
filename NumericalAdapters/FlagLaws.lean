import NumericalAdapters.Rich

/-! Exception evidence is relative to a supplier's independent reference
conditions. Missing reports cannot witness even an all-clear specification. -/
namespace NumericalAdapters

/-- A single report must answer every signal query in both directions. -/
def Reports (actual : Option FlagSet) (expected : Signal → Prop) : Prop :=
  ∃ flags, actual = some flags ∧ ∀ e, flags e = true ↔ expected e

namespace Reports
variable {f g : Option FlagSet} {p q : Signal → Prop}

theorem known (h : Reports f p) : f ≠ none := by
  obtain ⟨_, rfl, _⟩ := h
  simp

theorem unique (h : Reports f p) (k : Reports g p) : f = g := by
  obtain ⟨a, rfl, ha⟩ := h
  obtain ⟨b, rfl, hb⟩ := k
  congr 1
  funext e
  exact Bool.eq_iff_iff.mpr ((ha e).trans (hb e).symm)

theorem combine (h : Reports f p) (k : Reports g q) :
    Reports (FlagSet.combine f g) (fun e => p e ∨ q e) := by
  obtain ⟨a, rfl, ha⟩ := h
  obtain ⟨b, rfl, hb⟩ := k
  exact ⟨FlagSet.union a b, rfl, fun e => by simp [FlagSet.union, ha, hb]⟩

/-- Restore only the selected signals from saved state. -/
theorem restore {current saved : FlagSet}
    (h : Reports (some current) p) (k : Reports (some saved) q) (mask : FlagSet) :
    Reports (some fun e => if mask e then saved e else current e)
      (fun e => if mask e then q e else p e) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, k⟩ := k
  cases ha
  cases hb
  exact ⟨_, rfl, fun e => by cases hm : mask e <;> simp [hm, h, k]⟩
end Reports

namespace RichOp
variable {S W P V Q : Type*} {decode : W → Option ℝ} {out : V → Option ℝ}

/-- A local exception specification, possibly restricted to a site domain. -/
def ReportsOn (op : RichOp S W P decode) (guard : S → Prop)
    (raised : S → Signal → Prop) : Prop :=
  ∀ s, guard s → Reports (op.apply s).flags (raised s)

theorem ReportsOn.thenOp {a : RichOp S W P decode} {b : RichOp W V Q out}
    {ga : S → Prop} {gb : W → Prop} {p : S → Signal → Prop} {q : W → Signal → Prop}
    (ha : a.ReportsOn ga p) (hb : b.ReportsOn gb q) :
    (a.thenOp b).ReportsOn (fun s => ga s ∧ gb (a.apply s).word)
      (fun s e => p s e ∨ q (a.apply s).word e) :=
  fun s h => (ha s h.1).combine (hb _ h.2)

theorem unknown_resume (op : RichOp W V Q out) (r : Outcome W P) (h : r.flags = none) :
    (op.resume r).flags = none := by simp [resume, FlagSet.combine, h]
end RichOp

namespace Logged
variable {ι A B : Type*}

/-- Each occurrence has its own reference conditions, even if identifiers
repeat. The reference trace can use mathematical predicates without a
decision procedure. -/
def ReportsTrace (r : Logged ι A) (ref : List (ι × (Signal → Prop))) : Prop :=
  List.Forall₂ (fun event spec => event.site = spec.1 ∧
    ∀ e, event.raised e = true ↔ spec.2 e) r.sites ref

namespace ReportsTrace
variable {r : Logged ι A} {xs ys : List (ι × (Signal → Prop))}

theorem emit (site : ι) (a : A) {flags : FlagSet} {p : Signal → Prop}
    (h : Reports (some flags) p) : ReportsTrace (Logged.emit site a flags) [(site,p)] := by
  obtain ⟨_, he, h⟩ := h
  cases he
  exact .cons ⟨rfl,h⟩ .nil

theorem bind (h : ReportsTrace r xs) {k : A → Logged ι B}
    (hk : ReportsTrace (k r.value) ys) :
    ReportsTrace (Logged.bind r k) (xs ++ ys) := List.rel_append h hk

theorem branch {c : Logged ι Bool} {yes no : Unit → Logged ι A}
    (h : ReportsTrace c xs) {zs : List (ι × (Signal → Prop))}
    (hy : c.value = true → ReportsTrace (yes ()) ys)
    (hn : c.value = false → ReportsTrace (no ()) zs) :
    ReportsTrace (Logged.branch c yes no) (xs ++ if c.value then ys else zs) := by
  apply h.bind
  cases he : c.value
  · exact hn he
  · exact hy he

theorem finish (h : ReportsTrace r xs) (initial : FlagSet) (e : Signal) :
    Logged.finish initial r e = true ↔ initial e = true ∨ ∃ s ∈ xs, s.2 e := by
  rw [finish_iff]
  apply or_congr_right
  unfold ReportsTrace at h
  generalize r.sites = events at h ⊢
  induction h with
  | nil => simp
  | cons ht _ ih => simp [ht.2, ih]

end ReportsTrace
end Logged
end NumericalAdapters
