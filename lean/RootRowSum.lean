import RootMinorSupport

/-! Lemma 4.1. The replacement identity comes from a zero sum of rows,
additivity in one slot and vanishing on repeated rows. The determinant
laws, the choice and orientation of the minors, and the Cauchy–Binet
interpretation of their squared sum are separate inputs. -/

namespace RootRowSum

open OrthogonalComponents (sumTerms sumTerms_zero)
open RootMinorSupport (Support replaceRow root_minor_bound sum_erase)

variable {I J : Type} [DecidableEq I]

/-- Fill slot i with the given row, leaving all other rows in place. -/
def put (X : I → J → Int) (i : I) (x : J → Int) : I → J → Int :=
  fun j => if j = i then x else X j

/-- Only the determinant laws needed on the pivot rows are required.
For a matrix X, use the determinant of the submatrix in pivot order. -/
structure RowForm (inside : List I) (J : Type) where
  eval : (I → J → Int) → Int
  add : ∀ X i, i ∈ inside → ∀ x y,
    eval (put X i (fun j => x j + y j)) = eval (put X i x) + eval (put X i y)
  repeat_zero : ∀ X i j, i ∈ inside → j ∈ inside → i ≠ j → X i = X j → eval X = 0

omit [DecidableEq I] in
private theorem sum_append (f : I → Int) (xs ys : List I) :
    sumTerms f (xs ++ ys) = sumTerms f xs + sumTerms f ys := by
  induction xs with
  | nil => simp [sumTerms]
  | cons x xs ih => simp only [List.cons_append, sumTerms, ih, Int.add_assoc]

omit [DecidableEq I] in
private theorem map_sum (f : (J → Int) → Int)
    (add : ∀ x y, f (fun j => x j + y j) = f x + f y)
    (X : I → J → Int) (xs : List I) :
    sumTerms (fun i => f (X i)) xs = f (fun j => sumTerms (fun i => X i j) xs) := by
  induction xs with
  | nil =>
    have hz := add (fun _ => 0) (fun _ => 0)
    simp only [Int.add_zero] at hz
    simp only [sumTerms]
    omega
  | cons x xs ih =>
    simp only [sumTerms, ih]
    exact (add (X x) (fun j => sumTerms (fun i => X i j) xs)).symm

/-- In a zero-sum row family, the nonpivot rows replacing slot i
contribute the negative of the pivot in the induced row order. -/
theorem replacement_identity {inside : List I} (D : RowForm inside J)
    (X : I → J → Int) (outside : List I) (hn : inside.Nodup)
    (hz : ∀ j, sumTerms (fun i => X i j) (inside ++ outside) = 0)
    (i : I) (hi : i ∈ inside) :
    sumTerms (fun o => D.eval (put X i (X o))) outside = -D.eval X := by
  let f := fun x => D.eval (put X i x)
  have total := map_sum f (D.add X i hi) X (inside ++ outside)
  have zero : f (fun _ => 0) = 0 := (map_sum f (D.add X i hi) X []).symm
  rw [funext hz, zero, sum_append,
    sum_erase _ inside i hi] at total
  have rest : sumTerms (fun j => f (X j)) (inside.erase i) = 0 := by
    apply sumTerms_zero
    intro j hj
    have hne : i ≠ j := by
      intro he
      subst j
      exact (List.Nodup.not_mem_erase hn) hj
    apply D.repeat_zero _ i j hi (List.mem_of_mem_erase hj) hne
    simp [put, Ne.symm hne]
  have pivot : f (X i) = D.eval X := by
    apply congrArg D.eval
    funext j
    by_cases h : j = i <;> simp [put, h]
  rw [rest, pivot] at total
  change sumTerms (fun o => f (X o)) outside = _
  simp only [Int.add_zero] at total
  omega

/-- Squared-minor bound with a zero row sum replacing the k signed
equations. The orientation hypothesis compares a slot-ordered minor to
the same minor in the chosen coordinate order. -/
theorem minor_bound {inside : List I} (D : RowForm inside J)
    (X : I → J → Int) (outside : List I) (hn : inside.Nodup)
    (hz : ∀ j, sumTerms (fun i => X i j) (inside ++ outside) = 0)
    (p : Support I) (w : Support I → Int) (sign : I → I → Int)
    (all : List (Support I)) (hin : ∀ i, i ∈ inside → p i = true)
    (hp : D.eval X ≠ 0) (hw : w p = D.eval X) (hpall : p ∈ all)
    (hall : ∀ i o, i ∈ inside → o ∈ outside → replaceRow p i o ∈ all)
    (orient : ∀ i o, i ∈ inside → o ∈ outside →
      sign i o * w (replaceRow p i o) = D.eval (put X i (X o))) :
    (inside.length : Int) + 1 ≤ sumTerms (fun s => w s * w s) all := by
  apply root_minor_bound p inside outside w sign all hn hin (hw.symm ▸ hp) hpall hall
  intro i hi
  rw [hw, ← replacement_identity D X outside hn hz i hi]
  have align (xs : List I) (h : ∀ o, o ∈ xs → o ∈ outside) :
      sumTerms (fun o => sign i o * w (replaceRow p i o)) xs =
      sumTerms (fun o => D.eval (put X i (X o))) xs := by
    induction xs with
    | nil => rfl
    | cons o xs ih =>
      simp only [sumTerms, orient i o hi (h o List.mem_cons_self),
        ih (fun t ht => h t (List.mem_cons.mpr (Or.inr ht)))]
  exact align outside (fun _ h => h)

end RootRowSum
