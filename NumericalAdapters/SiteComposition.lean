import NumericalAdapters.Providers
import NumericalAdapters.Schedule

/-! Composition of supplied operation sites, including a shared intermediate.
The optional log counts provider invocations, not instructions inside a backend.
Algorithms can use the transfer rules without adopting a new program syntax. -/
namespace NumericalAdapters.SiteComposition
universe u v

theorem binding_refines {A S F : Type*} {rep : S → A → Prop}
    {decode : F → Option ℝ} (p : Providers.Binding rep decode) :
    Schedule.RefinesOn rep (ScalarRep decode) p.run p.model p.guard :=
  p.realizes

/-- Compute `first` once and make the same result available to the continuation. -/
def share {A B C : Type*} (first : A → B) (next : A × B → C) (a : A) : C :=
  let b := first a
  next (a,b)

theorem share_transfer {A B C X Y Z : Type*}
    {input : A → X → Prop} {middle : B → Y → Prop} {output : C → Z → Prop}
    {first : A → B} {next : A × B → C} {s1 : X → Y} {s2 : X × Y → Z}
    {g1 : X → Prop} {g2 : X × Y → Prop}
    (h1 : Schedule.RefinesOn input middle first s1 g1)
    (h2 : Schedule.RefinesOn (fun a x => input a.1 x.1 ∧ middle a.2 x.2)
      output next s2 g2) :
    Schedule.RefinesOn input output (share first next) (share s1 s2)
      (fun x => g1 x ∧ g2 (x,s1 x)) := by
  have lift : Schedule.RefinesOn input
      (fun (a : A × B) (x : X × Y) => input a.1 x.1 ∧ middle a.2 x.2)
      (fun a => (a,first a)) (fun x => (x,s1 x)) g1 :=
    fun a x ha hg => ⟨ha,h1 a x ha hg⟩
  exact lift.sequence h2

/-- One abstract operation proof, reusable by distinct backend bindings. -/
theorem unary_ternary_transfer {F : Type*} {decode : F → Option ℝ}
    (first : Providers.Unary decode) (next : Providers.Ternary decode)
    {spec1 : ℝ → ℝ} {spec2 : ℝ × ℝ × ℝ → ℝ}
    {error1 : ℝ → ℝ → ℝ → Prop} {error2 : ℝ × ℝ × ℝ → ℝ → ℝ → Prop}
    (h1 : OperationErrorOn spec1 first.model first.guard error1)
    (h2 : OperationErrorOn spec2 next.model next.guard error2)
    {a b c : F} {x y z : ℝ} (ha : decode a = some x)
    (hb : decode b = some y) (hc : decode c = some z)
    (g1 : first.guard x) (g2 : next.guard (first.model x,y,z)) :
    ∃ p r, decode (first.run a) = some p ∧
      decode (next.run (first.run a,b,c)) = some r ∧
      error1 x (spec1 x) p ∧ error2 (p,y,z) (spec2 (p,y,z)) r := by
  have hp := first.realizes a x ha g1
  exact ⟨_,_,hp,next.realizes (first.run a,b,c) (first.model x,y,z) ⟨hp,hb,hc⟩ g2,
    h1.bound x g1,h2.bound _ g2⟩

theorem exact_binary_unary_transfer {F : Type*} {decode : F → Option ℝ}
    (first : Providers.Binary decode) (next : Providers.Unary decode)
    {spec1 : ℝ × ℝ → ℝ} {spec2 : ℝ → ℝ} {error : ℝ → ℝ → ℝ → Prop}
    (h1 : Profiles.ExactProfile spec1 first.model first.guard)
    (h2 : OperationErrorOn spec2 next.model next.guard error)
    {a b : F} {x y : ℝ} (ha : decode a = some x) (hb : decode b = some y)
    (g1 : first.guard (x,y)) (g2 : next.guard (spec1 (x,y))) :
    ∃ r, decode (next.run (first.run (a,b))) = some r ∧
      error (spec1 (x,y)) (spec2 (spec1 (x,y))) r := by
  have hp := first.realizes (a,b) (x,y) ⟨ha,hb⟩ g1
  rw [h1.bound (x,y) g1] at hp
  exact next.transfer h2 hp g2

/-- An optional execution record. Labels identify supplied rounding sites. -/
structure Recorded (ι : Type u) (A : Type v) where
  value : A
  sites : List ι

namespace Recorded
def call {ι A B : Type*} (site : ι) (run : A → B) (a : A) : Recorded ι B :=
  ⟨run a,[site]⟩

def andThen {ι A B : Type*} (first : Recorded ι A)
    (next : A → Recorded ι B) : Recorded ι B :=
  let second := next first.value
  ⟨second.value, first.sites ++ second.sites⟩

def map {ι A B : Type*} (f : A → B) (a : Recorded ι A) : Recorded ι B :=
  ⟨f a.value,a.sites⟩

/-- Sharing retains one copy of the first site's log even if its value is read twice. -/
theorem shared_sites {ι A B C : Type*} (first : A → Recorded ι B)
    (next : A × B → Recorded ι C) (a : A) :
    ((first a).andThen (fun b => next (a,b))).sites =
      (first a).sites ++ (next (a,(first a).value)).sites := rfl

theorem shared_count {ι A B C : Type*} (first : A → Recorded ι B)
    (next : A × B → Recorded ι C) (a : A) :
    ((first a).andThen (fun b => next (a,b))).sites.length =
      (first a).sites.length + (next (a,(first a).value)).sites.length :=
  List.length_append

end Recorded
end NumericalAdapters.SiteComposition
