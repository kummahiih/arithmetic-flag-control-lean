import RootMinorSupport

/-! The strict root-lattice margin and a uniform rational perturbation.
All comparisons are over natural numbers after clearing denominators.
The determinant bounds in the final implication are geometric inputs. -/

namespace RootStabilityMargin

/-- Bernoulli's inequality with the denominators cleared. Truncated
subtraction makes the inequality trivial if k*b exceeds a+b. -/
theorem bernoulli (a b k : Nat) :
    (a+b)^k * (a+b-k*b) ≤ a^k * (a+b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : (a+b) * (a+b-(k+1)*b) ≤ a * (a+b-k*b) := by
      have h := Nat.mul_le_mul_right (k*b) (show a ≤ a+b by omega)
      rw [Nat.succ_mul, Nat.mul_sub, Nat.mul_add (a+b) (k*b),
        Nat.mul_add (a+b) a, Nat.mul_comm (a+b) a, Nat.mul_sub]
      omega
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ step)
    rw [← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_right_comm (a^k)]
    exact Nat.mul_le_mul_right a ih

/-- Uniform margin for one increase in the ambient rank. -/
theorem step_bound (n k : Nat) (hk : 0 < k) (hle : k ≤ n) :
    4 * (n+2)^k ≤ 3 * ((n+1)^k * (k+1)) := by
  have h := bernoulli (n+1) 1 k
  rw [Nat.mul_one] at h
  have hs : 4 * (n+2) ≤ 3 * ((k+1) * (n+2-k)) := by
    have hl := Nat.le_mul_of_pos_left (n-k) hk
    have he : k * (n+2-k) = k * (n-k) + k*2 := by
      rw [show n+2-k = (n-k)+2 by omega, Nat.mul_add]
    rw [Nat.succ_mul k, he]
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n+2-k by omega)
  calc
    _ = 4 * ((n+2)^k * (n+2-k)) := by ac_rfl
    _ ≤ 4 * ((n+1)^k * (n+2)) := Nat.mul_le_mul_left 4 h
    _ = (n+1)^k * (4 * (n+2)) := by ac_rfl
    _ ≤ (n+1)^k * (3 * ((k+1) * (n+2-k))) := Nat.mul_le_mul_left _ hs
    _ = _ := by ac_rfl

/-- The factor 4/3 is uniform in rank and is attained for n=2, k=1. -/
theorem uniform_margin (n k : Nat) (hk : 0 < k) (hkn : k < n) :
    4 * (n+1)^k ≤ 3 * (k+1)^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h : (n+1)^k ≤ (k+1)^n := by
      by_cases he : k = n
      · subst k; exact Nat.le_refl _
      · have := ih (by omega)
        omega
    rw [Nat.pow_succ (k+1)]
    exact Nat.le_trans (step_bound n k hk (by omega))
      (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ h))

/-- The strict margin in Lemma 4.1 holds in every proper positive rank. -/
theorem root_margin (n k : Nat) (hk : 0 < k) (hkn : k < n) :
    (n+1)^k < (k+1)^n := by
  have := uniform_margin n k hk hkn
  have hp : 0 < (n+1)^k := Nat.pow_pos (by omega)
  omega

open RootMinorSupport (Support replaceRow root_minor_bound)
open OrthogonalComponents (sumTerms)

/-- Apply the strict margin to the sum of squared minors. The signed
replacement relations and the identification of this sum with the
subgroup determinant are the geometric inputs. -/
theorem minor_stability {I : Type} [DecidableEq I] (n : Nat)
    (p : Support I) (inside outside : List I)
    (w : Support I → Int) (sign : I → I → Int) (all : List (Support I))
    (hk : 0 < inside.length) (hkn : inside.length < n)
    (hn : inside.Nodup) (hin : ∀ i, i ∈ inside → p i = true)
    (hp : w p ≠ 0) (hpall : p ∈ all)
    (hall : ∀ i o, i ∈ inside → o ∈ outside → replaceRow p i o ∈ all)
    (relations : ∀ i, i ∈ inside →
      sumTerms (fun o => sign i o * w (replaceRow p i o)) outside = -w p) :
    (n+1)^inside.length < (sumTerms (fun j => w j * w j) all).toNat ^ n := by
  have hb := root_minor_bound p inside outside w sign all hn hin hp hpall hall relations
  exact Nat.lt_of_lt_of_le (root_margin n _ hk hkn) (Nat.pow_le_pow_left (by omega) n)

/-- Bernoulli controls the loss at epsilon = 1/d. -/
theorem perturbation_loss (d p : Nat) (hd : 1 ≤ d) (hp : 8*p ≤ d) :
    3 * (d+1)^p < 4 * (d-1)^p := by
  have h := bernoulli (d-1) 2 p
  rw [show d-1+2 = d+1 by omega] at h
  have hs : 3 * (d+1) < 4 * (d+1-p*2) := by omega
  apply Nat.lt_of_mul_lt_mul_right (a := d+1)
  calc
    _ = (d+1)^p * (3 * (d+1)) := by ac_rfl
    _ < (d+1)^p * (4 * (d+1-p*2)) :=
      Nat.mul_lt_mul_of_pos_left hs (Nat.pow_pos (by omega))
    _ = 4 * ((d+1)^p * (d+1-p*2)) := by ac_rfl
    _ ≤ 4 * ((d-1)^p * (d+1)) := Nat.mul_le_mul_left 4 h
    _ = _ := by ac_rfl

/-- One denominator works simultaneously in every proper rank of A_n.
This is the perturbation inequality of Theorem 4.2 for epsilon = 1/d. -/
theorem root_perturbation (n k d : Nat) (hk : 0 < k) (hkn : k < n)
    (hd : 16*n*n ≤ d) :
    (d+1)^(2*k*n) * (n+1)^k < (d-1)^(2*k*n) * (k+1)^n := by
  have hp : 8 * (2*k*n) ≤ d := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.le_trans
      (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 16 (Nat.le_of_lt hkn))) hd
  have hpos : 0 < 2*k*n := Nat.mul_pos (Nat.mul_pos (by decide) hk) (by omega)
  have hl := perturbation_loss d (2*k*n) (by omega) hp
  have hr := uniform_margin n k hk hkn
  apply Nat.lt_of_mul_lt_mul_left (a := 3)
  calc
    _ = 3 * (d+1)^(2*k*n) * (n+1)^k := by ac_rfl
    _ < 4 * (d-1)^(2*k*n) * (n+1)^k :=
      Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos (by omega))
    _ = (d-1)^(2*k*n) * (4 * (n+1)^k) := by ac_rfl
    _ ≤ (d-1)^(2*k*n) * (3 * (k+1)^n) := Nat.mul_le_mul_left _ hr
    _ = _ := by ac_rfl

/-- Compare the two determinant estimates after a common Gram scaling.
For a rational Gram F with L*F integral take U,M to be determinants in
L*F, s = L*t^2 and c = d^2. The form estimates themselves are inputs. -/
theorem determinant_stability (n k d s c U M : Nat)
    (hk : 0 < k) (hkn : k < n) (hd : 16*n*n ≤ d) (hs : 0 < s)
    (hU : (s * (d-1)^2)^k * (k+1) ≤ c^k * U)
    (hM : c^n * M ≤ (s * (d+1)^2)^n * (n+1)) :
    M^k < U^n := by
  have h := root_perturbation n k d hk hkn hd
  have h' := Nat.mul_lt_mul_of_pos_left h (show 0 < s^(k*n) from Nat.pow_pos hs)
  apply Nat.lt_of_mul_lt_mul_left (a := c^(k*n))
  calc
    _ = (c^n * M)^k := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n k]
    _ ≤ ((s * (d+1)^2)^n * (n+1))^k := Nat.pow_le_pow_left hM k
    _ = s^(k*n) * ((d+1)^(2*k*n) * (n+1)^k) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n k, Nat.mul_pow, ← Nat.pow_mul,
        ← Nat.mul_assoc 2, Nat.mul_assoc (s^(k*n))]
    _ < s^(k*n) * ((d-1)^(2*k*n) * (k+1)^n) := h'
    _ = ((s * (d-1)^2)^k * (k+1))^n := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul,
        ← Nat.mul_assoc 2, Nat.mul_assoc (s^(k*n))]
    _ ≤ (c^k * U)^n := Nat.pow_le_pow_left hU n
    _ = _ := by rw [Nat.mul_pow, Nat.pow_mul]

end RootStabilityMargin
