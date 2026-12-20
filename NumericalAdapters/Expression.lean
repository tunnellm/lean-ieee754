import NumericalAdapters.Profiles

/-! Guarded expression execution with supplied operation semantics and schedules. -/
noncomputable section
namespace NumericalAdapters.Expression
universe u v w

inductive Term (Op : Type u) (ι : Type v) where
  | input : ι → Term Op ι
  | bin : Op → Term Op ι → Term Op ι → Term Op ι

def eval {Op : Type u} {ι : Type v} {α : Type w}
    (run : Op → α → α → α) (env : ι → α) : Term Op ι → α
  | .input i => env i
  | .bin op a b => run op (eval run env a) (eval run env b)

def Guards {Op : Type u} {ι : Type v} {V : Type w}
    (round : Op → V → V → V) (g : Op → V → V → Prop) (env : ι → V) : Term Op ι → Prop
  | .input _ => True
  | .bin op a b => Guards round g env a ∧ Guards round g env b ∧
      g op (eval round env a) (eval round env b)

def Audit {Op : Type u} {ι : Type v}
    (exact round : Op → ℝ → ℝ → ℝ) (error : Op → ℝ → ℝ → Prop)
    (env : ι → ℝ) : Term Op ι → Prop
  | .input _ => True
  | .bin op a b => Audit exact round error env a ∧ Audit exact round error env b ∧
      error op (exact op (eval round env a) (eval round env b)) (eval round env (.bin op a b))

/-- Compose operation refinement over an expression whose values may themselves
be vectors, matrices or recursive blocks. Guards inspect computed operands. -/
theorem relational_transfer {Op ι W V : Type*} (rep : W → V → Prop)
    (run : Op → W → W → W) (round : Op → V → V → V) (g : Op → V → V → Prop)
    (hr : ∀ op a b x y, rep a x → rep b y → g op x y → rep (run op a b) (round op x y))
    (words : ι → W) (env : ι → V) (he : ∀ i, rep (words i) (env i)) :
    ∀ t : Term Op ι, Guards round g env t → rep (eval run words t) (eval round env t) := by
  intro t
  induction t with
  | input i => intro _; exact he i
  | bin op a b ia ib => intro hg; exact hr op _ _ _ _ (ia hg.1) (ib hg.2.1) hg.2.2

theorem transfer {Op : Type u} {ι : Type v} {α : Type w}
    (decode : α → Option ℝ) (run : Op → α → α → α)
    (round : Op → ℝ → ℝ → ℝ) (g : Op → ℝ → ℝ → Prop)
    (hr : ∀ op a b x y, decode a=some x → decode b=some y → g op x y →
      decode (run op a b)=some (round op x y))
    (words : ι → α) (env : ι → ℝ) (he : ∀ i, decode (words i)=some (env i)) :
    ∀ t : Term Op ι, Guards round g env t → decode (eval run words t)=some (eval round env t) := by
  intro t
  induction t with
  | input i => intro _;exact he i
  | bin op a b ia ib => intro hg;exact hr op _ _ _ _ (ia hg.1) (ib hg.2.1) hg.2.2

theorem audit {Op : Type u} {ι : Type v}
    (exact round : Op → ℝ → ℝ → ℝ) (g : Op → ℝ → ℝ → Prop)
    (error : Op → ℝ → ℝ → Prop)
    (hb : ∀ op x y, g op x y → error op (exact op x y) (round op x y)) (env : ι → ℝ) :
    ∀ t : Term Op ι, Guards round g env t → Audit exact round error env t := by
  intro t
  induction t with
  | input _ => intro _;trivial
  | bin op a b ia ib => intro hg;exact ⟨ia hg.1,ib hg.2.1,hb op _ _ hg.2.2⟩

theorem mixed {Op : Type u} {ι : Type v} {α : Type w}
    (exact : Op → ℝ → ℝ → ℝ) (decode : α → Option ℝ) (run : Op → α → α → α)
    (round : Op → ℝ → ℝ → ℝ) (g : Op → ℝ → ℝ → Prop)
    (hr : ∀ op a b x y, decode a=some x → decode b=some y → g op x y →
      decode (run op a b)=some (round op x y))
    (u eta : ℝ) (hb : ∀ op x y, g op x y → Error.MixedError u eta (exact op x y) (round op x y))
    (words : ι → α) (env : ι → ℝ) (he : ∀ i, decode (words i)=some (env i))
    (t : Term Op ι) (hg : Guards round g env t) :
    decode (eval run words t)=some (eval round env t) ∧
      Audit exact round (fun _ => Error.MixedError u eta) env t :=
  ⟨transfer decode run round g hr words env he t hg,
    audit exact round g (fun _ => Error.MixedError u eta) hb env t hg⟩

@[simp] theorem eval_input {Op : Type u} {ι : Type v} {α : Type w}
    (run : Op → α → α → α) (env : ι → α) (i : ι) :
    eval run env (Term.input i)=env i := rfl
@[simp] theorem eval_bin {Op : Type u} {ι : Type v} {α : Type w}
    (run : Op → α → α → α) (env : ι → α) (op : Op) (a b : Term Op ι) :
    eval run env (.bin op a b)=run op (eval run env a) (eval run env b) := rfl
@[simp] theorem guards_input {Op : Type u} {ι : Type v}
    (round : Op → ℝ → ℝ → ℝ) (g : Op → ℝ → ℝ → Prop) (env : ι → ℝ) (i : ι) :
    Guards round g env (Term.input i) ↔ True := Iff.rfl
@[simp] theorem guards_bin {Op : Type u} {ι : Type v}
    (round : Op → ℝ → ℝ → ℝ) (g : Op → ℝ → ℝ → Prop) (env : ι → ℝ)
    (op : Op) (a b : Term Op ι) :
    Guards round g env (.bin op a b) ↔
      Guards round g env a ∧ Guards round g env b ∧ g op (eval round env a) (eval round env b) := Iff.rfl
@[simp] theorem audit_input {Op : Type u} {ι : Type v}
    (exact round : Op → ℝ → ℝ → ℝ) (error : Op → ℝ → ℝ → Prop) (env : ι → ℝ) (i : ι) :
    Audit exact round error env (Term.input i) ↔ True := Iff.rfl
@[simp] theorem audit_bin {Op : Type u} {ι : Type v}
    (exact round : Op → ℝ → ℝ → ℝ) (error : Op → ℝ → ℝ → Prop) (env : ι → ℝ)
    (op : Op) (a b : Term Op ι) :
    Audit exact round error env (.bin op a b) ↔
      Audit exact round error env a ∧ Audit exact round error env b ∧
        error op (exact op (eval round env a) (eval round env b)) (eval round env (.bin op a b)) := Iff.rfl

end NumericalAdapters.Expression
