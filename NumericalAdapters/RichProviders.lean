import NumericalAdapters.Rich
import NumericalAdapters.Providers

/-! A rich supplier can discharge existing finite proof obligations without
reimplementing execution. A finite supplier can add a certified reader but
cannot thereby claim knowledge of exception flags. -/
namespace NumericalAdapters.Providers

structure RichBinding {S A W : Type*} (rep : S → A → Prop)
    (decode : W → Option ℝ) (P : Type*) where
  operation : RichOp S W P decode
  model : A → ℝ
  guard : A → Prop
  realizes : ∀ s x, rep s x → guard x → operation.finiteOnly s = some (model x)

variable {S A W P : Type*} {rep : S → A → Prop} {decode : W → Option ℝ}

namespace RichBinding

def apply (p : RichBinding rep decode P) (s : S) := p.operation.apply s

def finiteOnly (p : RichBinding rep decode P) : Binding rep decode where
  model := p.model
  guard := p.guard
  run s := (p.apply s).word
  realizes s x hr hg := (p.operation.projection s).symm.trans (p.realizes s x hr hg)

theorem projection (p : RichBinding rep decode P) (s : S) :
    (p.apply s).finiteOnly = decode (p.finiteOnly.run s) := p.operation.projection s

theorem transfer (p : RichBinding rep decode P) {spec : A → ℝ}
    {error : A → ℝ → ℝ → Prop} {domain : A → Prop}
    (law : OperationErrorOn spec p.model domain error)
    {s : S} {x : A} (hr : rep s x) (hg : p.guard x) (hd : domain x) :
    ∃ y, (p.apply s).finiteOnly = some y ∧ error x (spec x) y :=
  ⟨_, p.realizes s x hr hg, law.bound x hd⟩

end RichBinding

def Binding.withReader (p : Binding rep decode) (r : Observation.Reader W P decode) :
    RichBinding rep decode P where
  operation := ⟨fun s => (p.run s, none), r⟩
  model := p.model
  guard := p.guard
  realizes s x hr hg := (r.agrees _).trans (p.realizes s x hr hg)

theorem Binding.withReader_finite (p : Binding rep decode) (r : Observation.Reader W P decode) :
    (p.withReader r).finiteOnly = p := rfl

theorem Binding.withReader_unknown (p : Binding rep decode) (r : Observation.Reader W P decode)
    (s : S) : ((p.withReader r).apply s).flags = none := rfl

end NumericalAdapters.Providers
