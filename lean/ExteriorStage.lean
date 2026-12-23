import BoundedFlagSearch
import StabilityCoordinateBounds

/-! Proposition 6.1 to Theorem 5.1. The input describes integer exterior
coordinates in each grade for one projected block. Validity, the compound
norm, the radius certificates and their geometric interpretation must be
supplied. We derive the finite decision and scaling of the semistability
test, rather than assuming a table of semistable indices. -/

namespace ExteriorStage

open GeneralHermite ScaledThreshold StabilityCoordinateBounds BoundedFlagSearch

def fullDet {n : Nat} (D : Nat) (H : Chart n) :=
  pivotProduct H * pivotProduct H * D

structure Data extends Previous where
  det_pos : 0 < det
  valid : Nat → List Int → Bool
  normSq : Chart rank → Nat → List Int → Nat
  radii : Chart rank → Nat → List Nat
  bound : ∀ H, Normal H → ∀ k, 0 < k → k < rank → ∀ w, valid k w = true →
    normSq H k w ^ rank ≤ fullDet det H ^ k → Bounded (radii H k) w
  homogeneous : ∀ H, Normal H → ∀ k, 0 < k → k < rank → ∀ w, valid k w = true →
    ∀ d, 0 < d → normSq (dilate d H) k w = normSq H k w * (d*d)^k

/-- strict=false accepts equality. The definition quantifies over all
vectors, with no bound on their coefficients. -/
def Stable (b : Data) (H : Chart b.rank) (strict : Bool) :=
  ∀ k, 0 < k → k < b.rank → ∀ w, b.valid k w = true →
    fullDet b.det H ^ k + strict.toNat ≤ b.normSq H k w ^ b.rank

def test (b : Data) (H : Chart b.rank) (strict : Bool) : Bool :=
  (List.range b.rank).all fun k =>
    decide (k = 0) || (box (b.radii H k)).all fun w =>
      !(b.valid k w) || decide
        (fullDet b.det H ^ k + strict.toNat ≤ b.normSq H k w ^ b.rank)

theorem test_iff (b : Data) (H : Chart b.rank) (hn : Normal H) (strict : Bool) :
    test b H strict = true ↔ Stable b H strict := by
  simp only [test,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',box_complete]
  constructor
  · intro h k hk hkr w hw
    by_cases hlt : fullDet b.det H ^ k < b.normSq H k w ^ b.rank
    · cases strict
      · exact Nat.le_of_lt hlt
      · exact hlt
    have hb := b.bound H hn k hk hkr w hw (Nat.le_of_not_gt hlt)
    have hw' := (h k hkr).resolve_left (Nat.ne_of_gt hk)
    exact (hw' w hb).resolve_left (by simp [hw])
  · intro h k hkr
    by_cases hk : k = 0
    · exact Or.inl hk
    refine Or.inr (fun w _ => ?_)
    cases hw : b.valid k w with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h k (by omega) hkr w hw)

theorem stable_dilate (b : Data) (H : Chart b.rank) (hn : Normal H)
    (hs : Stable b H false) (d : Nat) (hd : 0 < d) :
    Stable b (dilate d H) false := by
  intro k hk hkr w hw
  have h := hs k hk hkr w hw
  have he : fullDet b.det (dilate d H) = fullDet b.det H * (d*d)^b.rank := by
    unfold fullDet
    rw [(scale_chart hd H hn).2,Nat.mul_pow]
    ac_rfl
  change fullDet b.det H ^ k ≤ b.normSq H k w ^ b.rank at h
  change fullDet b.det (dilate d H) ^ k ≤ b.normSq (dilate d H) k w ^ b.rank
  rw [he,b.homogeneous H hn k hk hkr w hw d hd, Nat.mul_pow (fullDet b.det H),
    Nat.mul_pow (b.normSq H k w),
    ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm b.rank k]
  exact Nat.mul_le_mul_right _ h

/-- One successful bounded computation now suffices as the seed record
for the executable greedy solver. -/
def stage (b : Data) (H : Chart b.rank) (hn : Normal H) (ok : test b H false = true) :
    Stage where
  toPrevious := b.toPrevious
  det_pos := b.det_pos
  keep A := test b A false
  seed := H
  normal := hn
  scaled d hd := (test_iff b _ (scale_chart hd H hn).1 false).mpr
    (stable_dilate b H hn ((test_iff b H hn false).mp ok) d hd)

theorem local_iff (b : Data) (H : Chart b.rank) (hn : Normal H) (ok : test b H false = true)
    (q : Nat) (A : Chart b.rank) :
    A ∈ localCharts (stage b H hn ok) q ↔
      Normal A ∧ pivotProduct A = q ∧ Stable b A false := by
  refine (local_mem (stage b H hn ok) q A).trans ?_
  exact and_congr_right (fun ha => and_congr_right (fun _ => test_iff b A ha false))

end ExteriorStage
