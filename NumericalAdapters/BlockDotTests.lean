import NumericalAdapters.BlockDot

open NumericalAdapters.BlockDot

example {A : Type} (zero : A) (add mul : A → A → A)
    (x y : Fin 2 → Fin 0 → A) :
    execute zero add mul 1 0 x y = add zero zero := rfl

example {A : Type} (zero : A) (add mul : A → A → A)
    (x y : Fin 1 → Fin 1 → A) :
    execute zero add mul 0 1 x y = mul (x 0 0) (y 0 0) := rfl

/-- info: 'NumericalAdapters.BlockDot.decoded_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.BlockDot.decoded_execution
