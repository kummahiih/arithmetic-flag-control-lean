import GuardedTransport

/-! CXXXIII: normalized component sections, ordered correction
cancellation and finite energy ledgers. The section, cross-component
and metric ledger identities are explicit premises. No rational matrix
adjoint computation, real spectral theorem or Python correspondence
is inferred by the abstract model. -/

namespace OrthogonalComponents

open GuardedTransformation

/-- Normalize the adjoint inclusion by the supplied positive component
scale before entering this model. Target coefficient types may differ. -/
structure ComponentSystem (V : Type) (n : Nat) (T : Fin n → Type) where
  read : (i : Fin n) → V → T i
  embed : (i : Fin n) → T i → V
  zeroT : (i : Fin n) → T i
  zeroV : V
  same : ∀ i y, read i (embed i y) = y
  cross : ∀ i j, i ≠ j → ∀ y, read i (embed j y) = zeroT i
  embed_zero : ∀ i, embed i (zeroT i) = zeroV

def projector {V : Type} {n : Nat} {T : Fin n → Type}
    (c : ComponentSystem V n T) (i : Fin n) (x : V) : V :=
  c.embed i (c.read i x)

theorem section_injective {V : Type} {n : Nat} {T : Fin n → Type}
    (c : ComponentSystem V n T) (i : Fin n) (u v : T i)
    (h : c.embed i u = c.embed i v) : u = v := by
  have hh := congrArg (c.read i) h
  rw [c.same, c.same] at hh
  exact hh

theorem projector_idempotent {V : Type} {n : Nat} {T : Fin n → Type}
    (c : ComponentSystem V n T) (i : Fin n) (x : V) :
    projector c i (projector c i x) = projector c i x := by
  change c.embed i (c.read i (c.embed i (c.read i x))) =
    c.embed i (c.read i x)
  rw [c.same]

theorem projector_cross {V : Type} {n : Nat} {T : Fin n → Type}
    (c : ComponentSystem V n T) (i j : Fin n) (h : i ≠ j) (x : V) :
    projector c i (projector c j x) = c.zeroV := by
  change c.embed i (c.read i (c.embed j (c.read j x))) = c.zeroV
  rw [c.cross i j h, c.embed_zero]

theorem projector_own_read {V : Type} {n : Nat} {T : Fin n → Type}
    (c : ComponentSystem V n T) (i : Fin n) (x : V) :
    c.read i (projector c i x) = c.read i x :=
  c.same i (c.read i x)

def OrderedKernel {V : Type} {n : Nat} {T : Fin n → Type}
    (c : ComponentSystem V n T) (p : Fin n) (x : V) : Prop :=
  ∀ j : Fin n, p.val < j.val → c.read j x = c.zeroT j

/-- The selected component's entire normalized adjoint image lies
in its ordered kernel. -/
theorem own_component_in_guard {V : Type} {n : Nat} {T : Fin n → Type}
    (c : ComponentSystem V n T) (p : Fin n) (y : T p) :
    OrderedKernel c p (c.embed p y) := by
  intro j hj
  have hne : j ≠ p := by
    intro he
    have hv := congrArg (fun i : Fin n => i.val) he
    omega
  exact c.cross j p hne y

/-- If a supplied prefixMap map lands in the ordered kernel and fixes
it pointwise, its image is exactly that kernel. This is not a
construction of the prefixMap as a matrix sum. -/
theorem prefix_image_iff {V : Type} {n : Nat} {T : Fin n → Type}
    (c : ComponentSystem V n T) (p : Fin n) (prefixMap : V → V)
    (lands : ∀ x, OrderedKernel c p (prefixMap x))
    (fixes : ∀ x, OrderedKernel c p x → prefixMap x = x) (x : V) :
    OrderedKernel c p x ↔ ∃ y, prefixMap y = x := by
  constructor
  · intro hx
    exact ⟨x, fixes x hx⟩
  · intro h
    obtain ⟨y, hy⟩ := h
    rw [← hy]
    exact lands y

def sumTerms {X : Type} (f : X → Int) : List X → Int
  | [] => 0
  | x :: xs => f x + sumTerms f xs

theorem sumTerms_zero {X : Type} (f : X → Int) (xs : List X) :
    (∀ x, x ∈ xs → f x = 0) → sumTerms f xs = 0 := by
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    have hx := h x (List.mem_cons.mpr (Or.inl rfl))
    have ht := ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    simp only [sumTerms, hx, ht, Int.add_zero]

theorem sumTerms_nonnegative {X : Type} (f : X → Int) (xs : List X) :
    (∀ x, x ∈ xs → 0 ≤ f x) → 0 ≤ sumTerms f xs := by
  induction xs with
  | nil => intro _; simp [sumTerms]
  | cons x xs ih =>
    intro h
    have hx := h x (List.mem_cons.mpr (Or.inl rfl))
    have ht := ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    change 0 ≤ f x + sumTerms f xs
    omega

/-- The triangular identity is supplied coordinatewise. Every later
correction vanishes on the ordered domain, even for different target
types and arbitrary finite lists of correction factors. -/
theorem triangular_agreement {V C : Type} {n : Nat} {T : Fin n → Type}
    (c : ComponentSystem V n T) (p : Fin n)
    (r e : V → C → Int) (correction : (j : Fin n) → T j → C → Int)
    (later : List (Fin n))
    (allLater : ∀ j, j ∈ later → p.val < j.val)
    (neutral : ∀ j a, correction j (c.zeroT j) a = 0)
    (factor : ∀ x a, e x a = r x a +
      sumTerms (fun j => correction j (c.read j x) a) later)
    (x : V) (hx : OrderedKernel c p x) : r x = e x := by
  funext a
  have hz : sumTerms (fun j => correction j (c.read j x) a) later = 0 := by
    apply sumTerms_zero
    intro j hj
    rw [hx j (allLater j hj), neutral]
  rw [factor x a, hz, Int.add_zero]

/-- A nonnegative normalized component ledger gives the scaled norm
bound in integer-cleared units. The metric decomposition, scale
interpretation and denominator clearing are supplied premises. -/
theorem scaled_energy_bound {V : Type} {n : Nat} {T : Fin n → Type}
    (c : ComponentSystem V n T) (p : Fin n)
    (energy : V → Int) (q : (j : Fin n) → T j → Int)
    (others : List (Fin n))
    (ledger : ∀ x, energy x = q p (c.read p x) +
      sumTerms (fun j => q j (c.read j x)) others)
    (nonnegative : ∀ j y, 0 ≤ q j y)
    (scale : Int) (hs : 0 ≤ scale) (x : V) :
    scale * q p (c.read p x) ≤ scale * energy x := by
  have hsum : 0 ≤ sumTerms (fun j => q j (c.read j x)) others :=
    sumTerms_nonnegative _ _ (fun j _ => nonnegative j (c.read j x))
  have hm := Int.mul_nonneg hs hsum
  rw [ledger x, Int.mul_add]
  omega

/-- The bound is attained on the selected section because all other
components vanish. A nonzero geometric norm and the conversion to a
real operator-norm equality still require the metric model. -/
theorem energy_attainment {V : Type} {n : Nat} {T : Fin n → Type}
    (c : ComponentSystem V n T) (p : Fin n)
    (energy : V → Int) (q : (j : Fin n) → T j → Int)
    (others : List (Fin n))
    (notSelected : ∀ j, j ∈ others → j ≠ p)
    (ledger : ∀ x, energy x = q p (c.read p x) +
      sumTerms (fun j => q j (c.read j x)) others)
    (zeroEnergy : ∀ j, q j (c.zeroT j) = 0) (y : T p) :
    energy (c.embed p y) = q p y := by
  have hz : sumTerms (fun j => q j (c.read j (c.embed p y))) others = 0 := by
    apply sumTerms_zero
    intro j hj
    rw [c.cross j p (notSelected j hj), zeroEnergy]
  rw [ledger (c.embed p y), c.same, hz, Int.add_zero]

/-- Replacing a reference by a guarded equal map preserves a supplied
energy bound on the ordered domain. -/
theorem guarded_energy_bound {V B : Type} (f : GuardedMap V B)
    (sourceEnergy : V → Int) (targetEnergy : B → Int) (scale : Int)
    (bound : ∀ x, targetEnergy (f.reference x) ≤ scale * sourceEnergy x)
    (x : V) (h : f.guard x) :
    targetEnergy (f.replacement x) ≤ scale * sourceEnergy x := by
  rw [← f.agreement x h]
  exact bound x

end OrthogonalComponents
