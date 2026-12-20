import FP.Adapters.SelectedBinary
import FP.IEEE.Software.FMA

noncomputable section
namespace FP.Adapters.Selected
open FP.IEEE Interchange NumericalAdapters ModeProfile

def fma (I : Interchange) [I.Valid] (m : Mode) :
    Site I m (Providers.TripleRep I.decode?) Providers.Spec.fma (fun _ => True)
      (fun s => Spec.Fma I I I I (toIEEE m) s.1 s.2.1 s.2.2) where
  run s := Software.fma I (toIEEE m) s.1 s.2.1 s.2.2
  correct s := Software.fma_spec I (toIEEE m) s.1 s.2.1 s.2.2
  finite := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩ ⟨ha,hb,hc⟩ _ ho
    obtain ⟨q,hq,rfl⟩ := rational I ha
    obtain ⟨r,hr,rfl⟩ := rational I hb
    obtain ⟨t,ht,rfl⟩ := rational I hc
    dsimp only [Software.fma, Providers.Spec.fma] at ho ⊢
    rw [Software.mixedFma_finite I I I I (toIEEE m) a b c q r t hq hr ht]
    have hs := Software.roundWithMode_spec I (toIEEE m) (q*r+t)
      (Spec.fmaZeroSign (toIEEE m) (Datum.decode I a) (Datum.decode I b) (Datum.decode I c))
    rw [Rat.cast_add, Rat.cast_mul] at hs
    exact hs.finite ho

end FP.Adapters.Selected
