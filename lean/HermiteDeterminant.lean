import GeneralHermite

/-! A general square-matrix Laplace determinant and the triangular
matrix represented by a recursive Hermite chart. We list coordinates
and columns in reverse order, so the last-coordinate pivot becomes the
first diagonal entry. The determinant expansion is not defined as the
pivot product; it is computed independently on the matrix entries. -/

namespace HermiteDeterminant

open GeneralHermite

abbrev Matrix := List (List Int)

def removeAt : Nat → List Int → List Int
  | _, [] => []
  | 0, _::xs => xs
  | k+1, x::xs => x::removeAt k xs

def dropColumn (k : Nat) (M : Matrix) : Matrix := M.map (removeAt k)

def cofactorSum (minorDet : Matrix → Int) (M : Matrix) :
    List Int → Nat → Int → Int
  | [], _, _ => 0
  | x::xs, j, s =>
      s*x*minorDet (dropColumn j M) + cofactorSum minorDet M xs (j+1) (-s)

/-- Laplace expansion along the first row for square matrices;
the dimension is supplied explicitly to make recursion structural. -/
def determinant : Nat → Matrix → Int
  | 0, _ => 1
  | _+1, [] => 0
  | n+1, row::rows => cofactorSum (determinant n) rows row 0 1

def entries : (n : Nat) → Vec n → List Int
  | 0, _ => []
  | n+1, x => x.2::entries n x.1

theorem entries_length (n : Nat) (x : Vec n) : (entries n x).length=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (x.2::entries n x.1).length=n+1
    simp only [List.length_cons,ih]

def prependColumn : List Int → Matrix → Matrix
  | x::xs, row::rows => (x::row)::prependColumn xs rows
  | _, _ => []

theorem prepend_length (xs : List Int) (M : Matrix)
    (h : xs.length=M.length) : (prependColumn xs M).length=M.length := by
  induction xs generalizing M with
  | nil =>
    cases M with
    | nil => rfl
    | cons row rows => simp at h
  | cons x xs ih =>
    cases M with
    | nil => simp at h
    | cons row rows =>
      have he : xs.length=rows.length := by
        simp only [List.length_cons] at h
        omega
      change ((x::row)::prependColumn xs rows).length=(row::rows).length
      simp only [List.length_cons,ih rows he]

theorem prepend_width (xs : List Int) (M : Matrix) (n : Nat)
    (h : ∀ row, row ∈ M → row.length=n) :
    ∀ row, row ∈ prependColumn xs M → row.length=n+1 := by
  induction xs generalizing M with
  | nil =>
    intro row hr
    exact False.elim (List.not_mem_nil hr)
  | cons x xs ih =>
    cases M with
    | nil =>
      intro row hr
      exact False.elim (List.not_mem_nil hr)
    | cons r rs =>
      intro row hr
      change row ∈ (x::r)::prependColumn xs rs at hr
      rcases List.mem_cons.mp hr with hr | hr
      · rw [hr,List.length_cons,h r (List.mem_cons.mpr (Or.inl rfl))]
      · exact ih rs (fun u hu => h u (List.mem_cons.mpr (Or.inr hu))) row hr

theorem drop_prepend (xs : List Int) (M : Matrix)
    (h : xs.length=M.length) :
    dropColumn 0 (prependColumn xs M)=M := by
  induction xs generalizing M with
  | nil =>
    cases M with
    | nil => rfl
    | cons row rows => simp at h
  | cons x xs ih =>
    cases M with
    | nil => simp at h
    | cons row rows =>
      have he : xs.length=rows.length := by
        simp only [List.length_cons] at h
        omega
      change row::dropColumn 0 (prependColumn xs rows)=row::rows
      rw [ih rows he]

/-- In reversed coordinates a recursive upper triangular column chart
is a lower triangular square matrix. The new column is prepended. -/
def matrix : {n : Nat} → Chart n → Matrix
  | 0, .empty => []
  | n+1, .step H b a =>
    (a::List.replicate n 0)::prependColumn (entries n b) (matrix H)

theorem matrix_length {n : Nat} (H : Chart n) : (matrix H).length=n := by
  induction H with
  | empty => rfl
  | @step n H b a ih =>
    change ((a::List.replicate n 0)::prependColumn (entries n b) (matrix H)).length=n+1
    have he : (entries n b).length=(matrix H).length := by rw [entries_length,ih]
    simp only [List.length_cons,prepend_length _ _ he,ih]

theorem matrix_width {n : Nat} (H : Chart n) :
    ∀ row, row ∈ matrix H → row.length=n := by
  induction H with
  | empty =>
    intro row hr
    exact False.elim (List.not_mem_nil hr)
  | @step n H b a ih =>
    intro row hr
    change row ∈ (a::List.replicate n 0)::prependColumn (entries n b) (matrix H) at hr
    rcases List.mem_cons.mp hr with hr | hr
    · rw [hr,List.length_cons,List.length_replicate]
    · exact prepend_width (entries n b) (matrix H) n ih row hr

theorem cofactor_zero (f : Matrix → Int) (M : Matrix) (k j : Nat) (s : Int) :
    cofactorSum f M (List.replicate k 0) j s=0 := by
  induction k generalizing j s with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ,cofactorSum,Int.mul_zero,Int.zero_mul,
      Int.zero_add,ih]

/-- The determinant of the actual square matrix agrees with the
positive pivot product, and is independent of every off-diagonal entry. -/
theorem triangular_determinant {n : Nat} (H : Chart n) (hn : Normal H) :
    determinant n (matrix H) = (pivotProduct H : Int) := by
  induction H with
  | empty => rfl
  | @step n H b a ih =>
    change Normal H ∧ bounded H b ∧ 0<a at hn
    have he : (entries n b).length=(matrix H).length := by
      rw [entries_length,matrix_length]
    change determinant (n+1)
      ((a::List.replicate n 0)::prependColumn (entries n b) (matrix H)) =
      (a.toNat * pivotProduct H : Nat)
    simp only [determinant,cofactorSum,Int.one_mul,cofactor_zero,Int.add_zero]
    rw [drop_prepend _ _ he,ih hn.1,Int.natCast_mul]
    have ha : (a.toNat : Int)=a := by omega
    rw [ha]

/-- An actual duplicate-free coset transversal has cardinality equal
to the Laplace determinant of the normalized Hermite chart. -/
theorem determinant_index {n : Nat} (L : Subgroup n) (full : Full L) :
    ∃ H : Chart n, Normal H ∧ (∀ x, L.mem x ↔ spans H x) ∧
      (matrix H).length=n ∧ (∀ row, row ∈ matrix H → row.length=n) ∧
      (labels H).Nodup ∧ (labels H).length = (determinant n (matrix H)).toNat ∧
      (∀ x, ∃ r, r ∈ labels H ∧ L.mem (submul n x 1 r)) ∧
      (∀ r s, r ∈ labels H → s ∈ labels H →
        L.mem (submul n r 1 s) → r=s) := by
  obtain ⟨H,hn,bridge,hnd,hcount,hcover,hunique⟩ := finite_transversal L full
  refine ⟨H,hn,bridge,matrix_length H,matrix_width H,hnd,?_,hcover,hunique⟩
  rw [triangular_determinant H hn,hcount]
  omega

end HermiteDeterminant
