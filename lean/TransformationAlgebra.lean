import Std

/-! Independent algebraic identities for the typed-map layer.
No graph equality is identified with composition equality. The
function model proves the stated identities, not the Python evaluator
or its e-graph, nor the general Euclidean lattice quotient theorem. -/

namespace TransformationAlgebra

def thenMap {A B C : Type} (f : A → B) (g : B → C) : A → C :=
  fun x => g (f x)

def dualMap {A B : Type} (f : A → B) : (B → Int) → (A → Int) :=
  fun p x => p (f x)

theorem composition_assoc {A B C D : Type}
    (f : A → B) (g : B → C) (h : C → D) :
    thenMap (thenMap f g) h = thenMap f (thenMap g h) := rfl

theorem inverse_cancel {A B : Type} (f : A → B) (g : B → A)
    (h : ∀ x, g (f x) = x) : thenMap f g = id := by
  funext x
  exact h x

theorem dual_composition {A B C : Type} (f : A → B) (g : B → C) :
    dualMap (thenMap f g) = thenMap (dualMap g) (dualMap f) := rfl

theorem distribute_composition {A B C : Type} [Add B] [Add C]
    (f g : A → B) (h : B → C)
    (ha : ∀ x y, h (x + y) = h x + h y) :
    thenMap (fun x => f x + g x) h =
      (fun x => thenMap f h x + thenMap g h x) := by
  funext x
  exact ha (f x) (g x)

theorem dual_sum {A B : Type} [Add B] (f g : A → B) (p : B → Int)
    (ha : ∀ x y, p (x + y) = p x + p y) :
    dualMap (fun x => f x + g x) p =
      (fun x => dualMap f p x + dualMap g p x) := by
  funext x
  exact ha (f x) (g x)

/-- A bilinear pairing evaluated on a collective sum of three vectors. -/
theorem metric_three {V : Type} [Add V] (B : V → V → Int)
    (hl : ∀ x y z, B (x + y) z = B x z + B y z)
    (hr : ∀ x y z, B x (y + z) = B x y + B x z)
    (a b c : V) :
    B (a + b + c) (a + b + c) =
      (B a a + B b b + B c c) +
      (B a b + B b a) + (B a c + B c a) + (B b c + B c b) := by
  simp only [hl, hr]
  omega

/-- Coordinate quotient composition on a product of coefficient types.
This proves the coordinate-map identity, not equality of quotient metrics. -/
theorem successive_coordinates {A B C : Type} :
    thenMap (fun x : A × (B × C) => x.2)
      (fun y : B × C => y.2) = (fun x : A × (B × C) => x.2.2) := rfl

theorem cancellation_example :
    (16 + 5 + 10 : Int) + (-10 - 22 + 2) = 1 := by decide

end TransformationAlgebra
