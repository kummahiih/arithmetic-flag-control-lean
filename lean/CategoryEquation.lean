import FiltrationWords

/-!
Ordinary states over one label type V and one fixed connector. The two
ports are independent predicates. A product preserves its outside ports
and freezes every arrow from the first right port to the second left port.
Equality here is equality of these triples. Identity ports are excluded.
-/

namespace CategoryEquation

open LatticeFiltration.FiltrationWords

variable {V : Type}

structure State (V : Type) where
  left : V → Prop
  right : V → Prop
  arrow : V → V → Prop

instance : Add (State V) where
  add A B := ⟨fun u => A.left u ∨ B.left u, fun u => A.right u ∨ B.right u,
    fun u v => A.arrow u v ∨ B.arrow u v⟩

instance : Sub (State V) where
  sub A B := ⟨fun u => A.left u ∧ ¬ B.left u, fun u => A.right u ∧ ¬ B.right u,
    fun u v => A.arrow u v ∧ ¬ B.arrow u v⟩

instance : Mul (State V) where
  mul A B := ⟨A.left, B.right,
    fun u v => A.arrow u v ∨ B.arrow u v ∨ (A.right u ∧ B.left v)⟩

def C (S : V → Prop) : State V := ⟨S, S, fun _ _ => False⟩
def Z : State V := C (fun _ => False)
def U : State V := C (fun _ => True)

def Closed (H : State V) : Prop := (∀ u, ¬ H.left u) ∧ (∀ u, ¬ H.right u)
def close (A : State V) : State V := Z * A * Z

theorem seal_closed (A : State V) : Closed (close A) :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem seal_arrows (A : State V) : (close A).arrow = A.arrow := by
  funext u v
  apply propext
  change ((False ∨ A.arrow u v ∨ (False ∧ A.left v)) ∨ False ∨
    (A.right u ∧ False)) ↔ A.arrow u v
  simp

/-- Only the flat state C(S) is substituted for X. -/
def P (S : V → Prop) : State V := (U - C S) * C S

def residual (H : State V) (S : V → Prop) : State V := P S - (P S - H)

theorem product_arrows (S : V → Prop) (u v : V) :
    (P S).arrow u v ↔ ¬ S u ∧ S v := by
  change (False ∧ ¬ False ∨ False ∨ ((True ∧ ¬ S u) ∧ S v)) ↔ _
  simp

/-- Both output ports vanish, independently of the selection. -/
theorem residual_closed {H : State V} (h : Closed H) (S : V → Prop) :
    Closed (residual H S) := by
  constructor
  · intro u hu
    exact hu.2 ⟨hu.1, h.1 u⟩
  · intro u hu
    exact hu.2 ⟨hu.1, h.2 u⟩

/-- The two differences preserve precisely the violated prerequisites. -/
theorem residual_arrows (H : State V) (S : V → Prop) (u v : V) :
    (residual H S).arrow u v ↔ H.arrow u v ∧ ¬ S u ∧ S v := by
  change (P S).arrow u v ∧ ¬ ((P S).arrow u v ∧ ¬ H.arrow u v) ↔ _
  rw [product_arrows]
  constructor
  · rintro ⟨hp, hn⟩
    exact ⟨Classical.byContradiction (fun h => hn ⟨hp, h⟩), hp⟩
  · rintro ⟨he, hp⟩
    exact ⟨hp, fun h => h.2 he⟩

theorem closed_eq_zero {A : State V} (h : Closed A) :
    A = Z ↔ ∀ u v, ¬ A.arrow u v := by
  constructor
  · rintro rfl u v e
    exact e
  · intro ha
    cases A with
    | mk l r e =>
      change State.mk l r e = State.mk (fun _ => False) (fun _ => False) (fun _ _ => False)
      have hl : l = (fun _ => False) :=
        funext fun u => propext (iff_false_intro (h.1 u))
      have hr : r = (fun _ => False) :=
        funext fun u => propext (iff_false_intro (h.2 u))
      have he : e = (fun _ _ => False) :=
        funext fun u => funext fun v => propext (iff_false_intro (ha u v))
      rw [hl, hr, he]

/-- For closed H, equality of all three components is equivalent to
predecessor closure. Flatness of X is built into P. -/
theorem equation_iff_root {H : State V} (h : Closed H) (S : V → Prop) :
    P S - (P S - H) = Z ↔ Root H.arrow S := by
  change residual H S = Z ↔ _
  rw [closed_eq_zero (residual_closed h S)]
  constructor
  · intro empty u v e hv
    exact Classical.byContradiction fun hu =>
      empty u v ((residual_arrows H S u v).mpr ⟨e, hu, hv⟩)
  · intro root u v e
    obtain ⟨he, hu, hv⟩ := (residual_arrows H S u v).mp e
    exact hu (root u v he hv)

/-- The flat solutions determine exactly the reflexive reachability relation. -/
theorem recover_paths {H : State V} (h : Closed H) (u v : V) :
    Walk H.arrow u v ↔ ∀ S, P S - (P S - H) = Z → S v → S u := by
  simp only [equation_iff_root h, recover]

/-- A left-associated product of n+1 singletons, ending at position n. -/
def productTo (w : Nat → V) : Nat → State V
  | 0 => C (fun u => w 0 = u)
  | n+1 => productTo w n * C (fun u => w (n+1) = u)

theorem product_ports (w : Nat → V) (n : Nat) :
    (productTo w n).left = (fun u => w 0 = u) ∧
    (productTo w n).right = (fun u => w n = u) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => exact ⟨ih.1, rfl⟩

theorem product_adjacency (w : Nat → V) (n : Nat) (u v : V) :
    (productTo w n).arrow u v ↔ Adjacent w (n+1) u v := by
  induction n with
  | zero =>
    constructor
    · exact fun h => False.elim h
    · rintro ⟨i, hi, _, _⟩
      omega
  | succ n ih =>
    change ((productTo w n).arrow u v ∨ False ∨
      ((productTo w n).right u ∧ w (n+1) = v)) ↔ _
    rw [ih, (product_ports w n).2]
    constructor
    · rintro (⟨i, hi, hu, hv⟩ | h | ⟨hu, hv⟩)
      · exact ⟨i, by omega, hu, hv⟩
      · contradiction
      · exact ⟨n, by omega, hu, hv⟩
    · rintro ⟨i, hi, hu, hv⟩
      by_cases last : i = n
      · subst i
        exact Or.inr (Or.inr ⟨hu, hv⟩)
      · exact Or.inl ⟨i, by omega, hu, hv⟩

/-- H is the sealed word of length n. Use the empty ordinary state at n = 0. -/
def H (w : Nat → V) (n : Nat) : State V :=
  close (match n with | 0 => Z | m+1 => productTo w m)

theorem word_closed (w : Nat → V) (n : Nat) : Closed (H w n) :=
  seal_closed _

theorem word_arrows (w : Nat → V) (n : Nat) : (H w n).arrow = Adjacent w n := by
  unfold H
  rw [seal_arrows]
  funext u v
  apply propext
  cases n with
  | zero =>
    constructor
    · exact fun h => False.elim h
    · rintro ⟨i, hi, _, _⟩
      omega
  | succ n => exact product_adjacency w n u v

/-- For every word, the selected positions form an initial interval. -/
theorem word_equation (w : Nat → V) (n : Nat) (S : V → Prop) :
    P S - (P S - H w n) = Z ↔
      ∃ k ≤ n, ∀ i, i < n → (S (w i) ↔ i < k) := by
  rw [equation_iff_root (word_closed w n), word_arrows, word_cut]

/-- A cut cannot separate occurrences of the same label. -/
def LegalCut (w : Nat → V) (n k : Nat) : Prop :=
  k ≤ n ∧ ∀ i j, i < k → k ≤ j → j < n → w i ≠ w j

def Letters (w : Nat → V) (k : Nat) (u : V) : Prop := ∃ i < k, w i = u
def Covers (w : Nat → V) (n : Nat) : Prop := ∀ u, Letters w n u

/-- Coverage ensures that the word also determines S on the whole frame. -/
theorem roots_iff_legal_cuts (w : Nat → V) (n : Nat) (cover : Covers w n) (S : V → Prop) :
    P S - (P S - H w n) = Z ↔ ∃ k, LegalCut w n k ∧ S = Letters w k := by
  rw [word_equation]
  constructor
  · rintro ⟨k, hk, hs⟩
    refine ⟨k, ⟨hk, ?_⟩, ?_⟩
    · intro i j hi hj hjn e
      have h := (hs i (by omega)).mpr hi
      rw [e] at h
      have := (hs j hjn).mp h
      omega
    · funext u
      apply propext
      constructor
      · intro hu
        obtain ⟨i, hi, rfl⟩ := cover u
        exact ⟨i, (hs i hi).mp hu, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact (hs i (by omega)).mpr hi
  · rintro ⟨k, ⟨hk, legal⟩, rfl⟩
    refine ⟨k, hk, ?_⟩
    intro i hi
    constructor
    · rintro ⟨j, hj, he⟩
      exact Nat.lt_of_not_ge (fun h => legal j i hj h hi he)
    · exact fun hj => ⟨i, hj, rfl⟩

end CategoryEquation
