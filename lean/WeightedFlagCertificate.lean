import OrthogonalComponents

/-! LXXV/CXXXII: finite fixed-basis least-norm certificates.
Use integer coordinates and nonnegative integer convex numerators
with a positive common denominator. Rational clearing preserves this
calculus, but that representation bridge, global basis optimization,
tensor support extraction and Python execution are not proved here. -/

namespace WeightedFlagCertificate

open OrthogonalComponents (sumTerms sumTerms_zero sumTerms_nonnegative)

theorem sum_add {I : Type} (f g : I → Int) (xs : List I) :
    sumTerms (fun i => f i + g i) xs =
      sumTerms f xs + sumTerms g xs := by
  induction xs with
  | nil => simp [sumTerms]
  | cons i xs ih =>
    simp only [sumTerms, ih]
    omega

theorem sum_smul {I : Type} (k : Int) (f : I → Int) (xs : List I) :
    sumTerms (fun i => k * f i) xs = k * sumTerms f xs := by
  induction xs with
  | nil => simp [sumTerms]
  | cons i xs ih =>
    simp only [sumTerms, ih, Int.mul_add]

def dot {I : Type} (axes : List I) (x y : I → Int) : Int :=
  sumTerms (fun i => x i * y i) axes

theorem dot_comm {I : Type} (axes : List I) (x y : I → Int) :
    dot axes x y = dot axes y x := by
  simp only [dot, Int.mul_comm]

theorem dot_add_right {I : Type} (axes : List I) (x y z : I → Int) :
    dot axes x (fun i => y i + z i) = dot axes x y + dot axes x z := by
  simp only [dot, Int.mul_add, sum_add]

theorem dot_add_left {I : Type} (axes : List I) (x y z : I → Int) :
    dot axes (fun i => x i + y i) z = dot axes x z + dot axes y z := by
  simp only [dot, Int.add_mul, sum_add]

theorem dot_smul_right {I : Type} (axes : List I) (x y : I → Int) (k : Int) :
    dot axes x (fun i => k * y i) = k * dot axes x y := by
  unfold dot
  have hh : (fun i => x i * (k * y i)) = (fun i => k * (x i * y i)) := by
    funext i
    exact Int.mul_left_comm _ _ _
  rw [hh, sum_smul]

/-- An arbitrary finite list of weighted support vectors. Repetitions
are allowed: the actual support extraction is a separate task. -/
def combo {I : Type} (support : List (Int × (I → Int))) (i : I) : Int :=
  sumTerms (fun t => t.1 * t.2 i) support

theorem dot_combo {I : Type} (axes : List I) (x : I → Int)
    (support : List (Int × (I → Int))) :
    dot axes x (combo support) =
      sumTerms (fun t => t.1 * dot axes x t.2) support := by
  induction support with
  | nil =>
    change sumTerms (fun i => x i * 0) axes = 0
    apply sumTerms_zero
    intro i _
    exact Int.mul_zero _
  | cons t ts ih =>
    change dot axes x (fun i => t.1 * t.2 i + combo ts i) =
      t.1 * dot axes x t.2 + sumTerms (fun s => s.1 * dot axes x s.2) ts
    rw [dot_add_right, dot_smul_right, ih]

/-- Every support pairing dominates the candidate squared norm.
Multiplying by nonnegative convex numerators and adding preserves
that lower bound with the total numerator mass. -/
theorem weighted_support_bound {I : Type} (axes : List I) (x : I → Int)
    (support : List (Int × (I → Int)))
    (nonnegative : ∀ t, t ∈ support → 0 ≤ t.1)
    (supports : ∀ t, t ∈ support → dot axes x x ≤ dot axes x t.2) :
    sumTerms (fun t => t.1) support * dot axes x x ≤
      sumTerms (fun t => t.1 * dot axes x t.2) support := by
  induction support with
  | nil => simp [sumTerms]
  | cons t ts ih =>
    have ht : t ∈ t :: ts := List.mem_cons.mpr (Or.inl rfl)
    have hn := nonnegative t ht
    have hs := supports t ht
    have hm := Int.mul_nonneg hn (show 0 ≤ dot axes x t.2 - dot axes x x by omega)
    rw [Int.mul_sub] at hm
    have hh := ih
      (fun s hs => nonnegative s (List.mem_cons.mpr (Or.inr hs)))
      (fun s hs => supports s (List.mem_cons.mpr (Or.inr hs)))
    simp only [sumTerms, Int.add_mul]
    omega

theorem norm_expand {I : Type} (axes : List I) (x d : I → Int) :
    dot axes (fun i => x i + d i) (fun i => x i + d i) =
      dot axes x x + 2 * dot axes x d + dot axes d d := by
  simp only [dot_add_right, dot_add_left, dot_comm axes d x]
  omega

/-- This proves the fixed-basis supporting-hyperplane implication
from actual coordinate convex membership of a competitor x+d.
The candidate itself is assumed to belong to the hull when applying
this inequality as a minimization theorem. -/
theorem least_norm_displacement {I : Type} (axes : List I) (x d : I → Int)
    (support : List (Int × (I → Int))) (denom : Int)
    (positive : 0 < denom) (mass : sumTerms (fun t => t.1) support = denom)
    (nonnegative : ∀ t, t ∈ support → 0 ≤ t.1)
    (supports : ∀ t, t ∈ support → dot axes x x ≤ dot axes x t.2)
    (membership : ∀ i, combo support i = denom * (x i + d i)) :
    dot axes x x + dot axes d d ≤
      dot axes (fun i => x i + d i) (fun i => x i + d i) := by
  have hf : combo support = (fun i => denom * (x i + d i)) :=
    funext membership
  have he := dot_combo axes x support
  rw [hf, dot_smul_right, dot_add_right, Int.mul_add] at he
  have hb := weighted_support_bound axes x support nonnegative supports
  rw [mass, ← he] at hb
  have hn : 0 ≤ dot axes x d := by
    by_cases h : 0 ≤ dot axes x d
    · exact h
    · have hp := Int.mul_pos positive (show 0 < -(dot axes x d) by omega)
      rw [Int.mul_neg] at hp
      omega
  rw [norm_expand]
  omega

theorem square_nonnegative (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have hh := Int.mul_nonneg hn hn
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hh

theorem norm_nonnegative {I : Type} (axes : List I) (d : I → Int) :
    0 ≤ dot axes d d :=
  sumTerms_nonnegative _ _ (fun i _ => square_nonnegative (d i))

theorem zero_norm_coordinates {I : Type} (axes : List I) (d : I → Int)
    (h : dot axes d d = 0) : ∀ i, i ∈ axes → d i = 0 := by
  induction axes with
  | nil => intro i hi; simp at hi
  | cons a rest ih =>
    have ha := square_nonnegative (d a)
    have hr := norm_nonnegative rest d
    change d a * d a + dot rest d d = 0 at h
    have ha0 : d a * d a = 0 := by omega
    have hd0 : d a = 0 := by
      rcases Int.mul_eq_zero.mp ha0 with h0 | h0 <;> exact h0
    have ht : dot rest d d = 0 := by omega
    intro i hi
    rcases List.mem_cons.mp hi with same | later
    · rw [same]
      exact hd0
    · exact ih ht i later

/-- A competitor attaining at most the certified minimum has zero
displacement on every enumerated coordinate. -/
theorem unique_on_axes {I : Type} (axes : List I) (x d : I → Int)
    (lower : dot axes x x + dot axes d d ≤
      dot axes (fun i => x i + d i) (fun i => x i + d i))
    (tie : dot axes (fun i => x i + d i) (fun i => x i + d i) ≤ dot axes x x) :
    ∀ i, i ∈ axes → d i = 0 := by
  have hn := norm_nonnegative axes d
  have hz : dot axes d d = 0 := by omega
  exact zero_norm_coordinates axes d hz

/-- A zero weighted score does not certify every coordinate.
This exact integer control omits the second coordinate. -/
theorem zero_score_counterexample :
    (1 * 0 * 0 + 0 * 1 * 1 : Int) = 0 ∧ (1 : Int) ≠ 0 := by decide

end WeightedFlagCertificate
