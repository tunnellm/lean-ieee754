import NumericalAdapters.DependentSchedule

/-! Fixed finite block circuits with supplied leaf kernels and reconstruction
operations. The value/representation families may depend on depth. Node labels
specify arity and local operation order; no coefficient tables or FFT/Strassen
identities are built into the interpreter. -/
namespace NumericalAdapters.Circuit
universe u v

inductive Code (Leaf : Type u) (Node : ℕ → Type v) (arity : ∀ n, Node n → ℕ) :
    ℕ → Type (max u v)
  | leaf (label : Leaf) : Code Leaf Node arity 0
  | node (n : ℕ) (label : Node n) (children : Fin (arity n label) → Code Leaf Node arity n) :
      Code Leaf Node arity (n+1)

variable {Leaf : Type*} {Node : ℕ → Type*} {arity : ∀ n, Node n → ℕ}

def eval {S : ℕ → Type*} (leaf : Leaf → S 0)
    (join : ∀ n (label : Node n), (Fin (arity n label) → S n) → S (n+1)) :
    {n : ℕ} → Code Leaf Node arity n → S n
  | _, .leaf label => leaf label
  | _, .node n label children => join n label (fun i => eval leaf join (children i))

def Guards {S : ℕ → Type*} (leaf : Leaf → S 0)
    (join : ∀ n (label : Node n), (Fin (arity n label) → S n) → S (n+1))
    (leafGuard : Leaf → Prop) (nodeGuard : ∀ n (label : Node n), (Fin (arity n label) → S n) → Prop) :
    {n : ℕ} → Code Leaf Node arity n → Prop
  | _, .leaf label => leafGuard label
  | _, .node n label children =>
      (∀ i, Guards leaf join leafGuard nodeGuard (children i)) ∧
        nodeGuard n label (fun i => eval leaf join (children i))

/-- Optional local profile propositions are evaluated at the actual computed
children and output. They may retain exact, mixed, relative or correlated laws. -/
def ProfilesAt {S : ℕ → Type*} (leaf : Leaf → S 0)
    (join : ∀ n (label : Node n), (Fin (arity n label) → S n) → S (n+1))
    (leafProfile : Leaf → S 0 → Prop)
    (nodeProfile : ∀ n (label : Node n), (Fin (arity n label) → S n) → S (n+1) → Prop)
    {n : ℕ} (code : Code Leaf Node arity n) : Prop :=
  Guards leaf join (fun label => leafProfile label (leaf label))
    (fun n label xs => nodeProfile n label xs (join n label xs)) code

/-- Child order and each supplied reconstruction operation are unchanged.
Node refinement consumes the full represented child family. -/
theorem transfer {W V : ℕ → Type*} {rep : ∀ n, W n → V n → Prop}
    {storedLeaf : Leaf → W 0} {leaf : Leaf → V 0}
    {run : ∀ n (label : Node n), (Fin (arity n label) → W n) → W (n+1)}
    {join : ∀ n (label : Node n), (Fin (arity n label) → V n) → V (n+1)}
    {leafGuard : Leaf → Prop} {nodeGuard : ∀ n (label : Node n), (Fin (arity n label) → V n) → Prop}
    (leaves : ∀ label, leafGuard label → rep 0 (storedLeaf label) (leaf label))
    (nodes : ∀ n label, Schedule.RefinesOn (fun a x => ∀ i, rep n (a i) (x i)) (rep (n+1))
      (run n label) (join n label) (nodeGuard n label))
    {n : ℕ} (code : Code Leaf Node arity n) (hg : Guards leaf join leafGuard nodeGuard code) :
    rep n (eval storedLeaf run code) (eval leaf join code) := by
  induction code with
  | leaf label => exact leaves label hg
  | node n label children ih => exact nodes n label _ _ (fun i => ih i (hg.1 i)) hg.2

theorem profiles {V : ℕ → Type*} {leaf : Leaf → V 0}
    {join : ∀ n (label : Node n), (Fin (arity n label) → V n) → V (n+1)}
    {leafGuard : Leaf → Prop} {nodeGuard : ∀ n (label : Node n), (Fin (arity n label) → V n) → Prop}
    {leafProfile : Leaf → V 0 → Prop}
    {nodeProfile : ∀ n (label : Node n), (Fin (arity n label) → V n) → V (n+1) → Prop}
    (leaves : ∀ label, leafGuard label → leafProfile label (leaf label))
    (nodes : ∀ n label xs, nodeGuard n label xs → nodeProfile n label xs (join n label xs))
    {n : ℕ} (code : Code Leaf Node arity n) (hg : Guards leaf join leafGuard nodeGuard code) :
    ProfilesAt leaf join leafProfile nodeProfile code := by
  induction code with
  | leaf label => exact leaves label hg
  | node n label children ih => exact ⟨fun i => ih i (hg.1 i),nodes n label _ hg.2⟩

/-- Execution transfer and local analysis remain separate hypotheses. -/
theorem transfer_with_profiles {W V : ℕ → Type*} {rep : ∀ n, W n → V n → Prop}
    {storedLeaf : Leaf → W 0} {leaf : Leaf → V 0}
    {run : ∀ n (label : Node n), (Fin (arity n label) → W n) → W (n+1)}
    {join : ∀ n (label : Node n), (Fin (arity n label) → V n) → V (n+1)}
    {leafGuard : Leaf → Prop} {nodeGuard : ∀ n (label : Node n), (Fin (arity n label) → V n) → Prop}
    {leafProfile : Leaf → V 0 → Prop}
    {nodeProfile : ∀ n (label : Node n), (Fin (arity n label) → V n) → V (n+1) → Prop}
    (leaves : ∀ label, leafGuard label → rep 0 (storedLeaf label) (leaf label))
    (nodes : ∀ n label, Schedule.RefinesOn (fun a x => ∀ i, rep n (a i) (x i)) (rep (n+1))
      (run n label) (join n label) (nodeGuard n label))
    (leafLaws : ∀ label, leafGuard label → leafProfile label (leaf label))
    (nodeLaws : ∀ n label xs, nodeGuard n label xs → nodeProfile n label xs (join n label xs))
    {n : ℕ} (code : Code Leaf Node arity n) (hg : Guards leaf join leafGuard nodeGuard code) :
    rep n (eval storedLeaf run code) (eval leaf join code) ∧
      ProfilesAt leaf join leafProfile nodeProfile code :=
  ⟨transfer leaves nodes code hg,profiles leafLaws nodeLaws code hg⟩

end NumericalAdapters.Circuit
