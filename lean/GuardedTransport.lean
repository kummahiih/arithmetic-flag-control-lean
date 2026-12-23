import GuardedTransformation

/-! CXXXI: restricted transport in typed coefficient models.
This proves product and generator congruence, finite linear-combination
congruence, and the lexicographic all-later kernel criterion. Actual
Kronecker and compound matrix functoriality remain external premises. -/

namespace GuardedTransport

open TransformationAlgebra GuardedTransformation

/-- Coordinate pairs carry the original guard on their first factor. -/
def productStep {A B M N : Type} (f : GuardedMap A B)
    (factor : M → N) : GuardedMap (A × M) (B × N) where
  reference := fun x => (f.reference x.1, factor x.2)
  replacement := fun x => (f.replacement x.1, factor x.2)
  guard := fun x => f.guard x.1
  agreement := by
    intro x h
    exact Prod.ext (f.agreement x.1 h) rfl

theorem product_restricted {S A B M N : Type} (f : GuardedMap A B)
    (entry : S → A) (factor : M → N)
    (h : ∀ s, f.guard (entry s)) :
    thenMap (fun x : S × M => (entry x.1, x.2))
      (productStep f factor).reference =
    thenMap (fun x : S × M => (entry x.1, x.2))
      (productStep f factor).replacement :=
  restricted_equality (productStep f factor)
    (fun x : S × M => (entry x.1, x.2)) (fun x => h x.1)

/-- Every original detector still vanishes on the lifted generators. -/
theorem lifted_detector {S A D M : Type} (entry : S → A)
    (detector : A → D) (zero : D)
    (h : ∀ s, detector (entry s) = zero) (x : S × M) :
    (detector (entry x.1), x.2) = (zero, x.2) :=
  Prod.ext (h x.1) rfl

theorem all_lifted_detectors {I S A D M : Type} (entry : S → A)
    (detectors : I → A → D) (zero : D)
    (h : ∀ i s, detectors i (entry s) = zero)
    (i : I) (x : S × M) :
    (detectors i (entry x.1), x.2) = (zero, x.2) :=
  lifted_detector entry (detectors i) zero (h i) x

/-- Equality on pure generators for any supplied tensor evaluation. -/
theorem generator_agreement {S A B M N T : Type}
    (f : GuardedMap A B) (entry : S → A) (factor : M → N)
    (pairing : B → N → T) (h : ∀ s, f.guard (entry s))
    (x : S × M) :
    pairing (f.reference (entry x.1)) (factor x.2) =
      pairing (f.replacement (entry x.1)) (factor x.2) := by
  rw [f.agreement (entry x.1) (h x.1)]

/-- A finite list of integer coefficients and abstract generators. -/
def linearEvaluation {X : Type} (term : X → Int) :
    List (Int × X) → Int
  | [] => 0
  | x :: xs => x.1 * term x.2 + linearEvaluation term xs

theorem linearEvaluation_congr {X : Type} (f g : X → Int)
    (h : ∀ x, f x = g x) (xs : List (Int × X)) :
    linearEvaluation f xs = linearEvaluation g xs := by
  have he : f = g := funext h
  rw [he]

/-- Equality extends to arbitrary finite integer combinations of the
pure generator evaluations. No tensor quotient is constructed here. -/
theorem tensor_linear_restricted {S A B M N : Type}
    (f : GuardedMap A B) (entry : S → A) (factor : M → N)
    (pairing : B → N → Int) (h : ∀ s, f.guard (entry s))
    (xs : List (Int × (S × M))) :
    linearEvaluation
      (fun x => pairing (f.reference (entry x.1)) (factor x.2)) xs =
    linearEvaluation
      (fun x => pairing (f.replacement (entry x.1)) (factor x.2)) xs := by
  apply linearEvaluation_congr
  intro x
  exact generator_agreement f entry factor pairing h x

/-- Exterior or multilinear evaluations agree when all arguments lie
in the certified domain; alternatingness is not needed for congruence. -/
theorem tuple_restricted {S A B T : Type} (k : Nat)
    (f : GuardedMap A B) (entry : S → A)
    (evaluate : (Fin k → B) → T)
    (h : ∀ s, f.guard (entry s)) (xs : Fin k → S) :
    evaluate (fun i => f.reference (entry (xs i))) =
      evaluate (fun i => f.replacement (entry (xs i))) := by
  apply congrArg evaluate
  funext i
  exact f.agreement (entry (xs i)) (h (xs i))

def signedArea (x y : Int × Int) : Int :=
  x.1 * y.2 - x.2 * y.1

theorem signed_area_restricted {S A : Type}
    (f : GuardedMap A (Int × Int)) (entry : S → A)
    (h : ∀ s, f.guard (entry s)) (u v : S) :
    signedArea (f.reference (entry u)) (f.reference (entry v)) =
      signedArea (f.replacement (entry u)) (f.replacement (entry v)) := by
  rw [f.agreement (entry u) (h u), f.agreement (entry v) (h v)]

/-- The lifted composition law is an explicit assumption. Once
available, restricted equality transports to the lifted maps. -/
theorem supplied_lift_law {S A B U V W : Type}
    (f : GuardedMap A B) (entry : S → A)
    (h : ∀ s, f.guard (entry s))
    (liftEntry : U → V) (liftR liftE : V → W)
    (liftRestricted : (S → B) → (U → W))
    (hr : thenMap liftEntry liftR =
      liftRestricted (thenMap entry f.reference))
    (he : thenMap liftEntry liftE =
      liftRestricted (thenMap entry f.replacement)) :
    thenMap liftEntry liftR = thenMap liftEntry liftE := by
  rw [hr, he, restricted_equality f entry h]

/-- Later pairs are ordered lexicographically, with a possibly
different finite inner family and intermediate type for each block. -/
def LaterPairGuard {n : Nat} {m : Fin n → Nat}
    {A D : Type} {B : Fin n → Type}
    (outer : (i : Fin n) → A → B i)
    (inner : (i : Fin n) → Fin (m i) → B i → D)
    (zero : D) (p : Fin n) (q : Fin (m p)) (x : A) : Prop :=
  ∀ (i : Fin n) (j : Fin (m i)),
    (p.val < i.val ∨ (p = i ∧ q.val < j.val)) →
      inner i j (outer i x) = zero

/-- All later pairs force every later outer block to vanish, provided
the inner family detects zero jointly. The converse needs preservation
of zero, as actual linear maps have. -/
theorem later_pair_iff {n : Nat} {m : Fin n → Nat}
    {A D : Type} {B : Fin n → Type}
    (outer : (i : Fin n) → A → B i)
    (inner : (i : Fin n) → Fin (m i) → B i → D)
    (zeroB : (i : Fin n) → B i) (zeroD : D)
    (joint : ∀ (i : Fin n) (y : B i),
      (∀ j : Fin (m i), inner i j y = zeroD) → y = zeroB i)
    (preservesZero : ∀ (i : Fin n) (j : Fin (m i)),
      inner i j (zeroB i) = zeroD)
    (p : Fin n) (q : Fin (m p)) (x : A) :
    LaterPairGuard outer inner zeroD p q x ↔
      (∀ i : Fin n, p.val < i.val → outer i x = zeroB i) ∧
      (∀ j : Fin (m p), q.val < j.val →
        inner p j (outer p x) = zeroD) := by
  constructor
  · intro h
    constructor
    · intro i hi
      apply joint i
      intro j
      exact h i j (Or.inl hi)
    · intro j hj
      exact h p j (Or.inr ⟨rfl, hj⟩)
  · intro h i j hij
    rcases hij with hi | ⟨heq, hj⟩
    · rw [h.1 i hi]
      exact preservesZero i j
    · subst i
      exact h.2 j hj

/-- Concrete two-coordinate joint detection and omitted-row control. -/
def splitInner (j : Fin 2) (v : Int × Int) : Int :=
  if j.val = 0 then v.1 else v.2

theorem split_joint (v : Int × Int)
    (h : ∀ j : Fin 2, splitInner j v = 0) : v = (0, 0) := by
  have h0 := h (0 : Fin 2)
  have h1 := h (1 : Fin 2)
  change v.1 = 0 at h0
  change v.2 = 0 at h1
  exact Prod.ext h0 h1

theorem omitted_inner_counterexample :
    splitInner (0 : Fin 2) (0, 5) = 0 ∧
      splitInner (1 : Fin 2) (0, 5) ≠ 0 := by decide

end GuardedTransport
