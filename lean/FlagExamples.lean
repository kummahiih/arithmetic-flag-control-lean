import FlagRealizations

/-! Closed examples. The cubic optimization uses the general verified
solver and the rank-one predicate, which accepts every chart. -/

namespace FlagExamples

open BoundedFlagSearch FlagRealizations ArithmeticGuards

def line : Stage where
  rank := 1
  positive := by decide
  det := 1
  det_pos := by decide
  keep := fun _ => true
  seed := .step .empty () 1
  normal := ⟨trivial,trivial,by decide⟩
  scaled := fun _ _ => rfl

def cubic := [line,line,line,line]

theorem cubic_tuple : solve start cubic 0 = [1,2,3,4] := by decide

theorem cubic_index : minimumIndex cubic = 24 := by
  rw [minimumIndex, cubic_tuple]
  rfl

/-- All twelve minimizers, and the exclusion of every lower index,
follow without enumerating the 201677 charts in the Python cross-check. -/
theorem cubic_minimum :
    (family start cubic 0).count 24 = 12 ∧
    ∀ H, GeneralHermite.Normal H → passes start cubic 0 H →
      24 ≤ GeneralHermite.pivotProduct H ∧
      (24 = GeneralHermite.pivotProduct H ↔ [1,2,3,4] = indices cubic H) := by
  obtain ⟨_,he,hop⟩ := realization_minimum cubic
  rw [cubic_index, cubic_tuple] at he hop
  exact ⟨he.trans (by decide), fun H hn hp => (hop H hn hp).2⟩

theorem cubic_ambient (d : Nat) :
    let X := AgreementLiftCount.extend (family start cubic 0) (AgreementLiftCount.ordinary d)
    X.count 24 = 12 * 24^d ∧ ∀ u, 0 < X.count u → 24 ≤ u := by
  have h := ambient_optimum cubic d
  dsimp only at h
  rw [cubic_index, cubic_tuple] at h
  have he : WeightedIndexEnumeration.weight (blocks start cubic) [1,2,3,4] = 12 := by decide
  rw [he] at h
  exact ⟨h.1,h.2.2⟩

-- Table 1, the unfiltered column. The semistability tests in rank three
-- are separate finite Python computations.
theorem ternary_totals :
    [1,2,3,4].map (fun q => (IndexCharts.charts 3 q).length) = [1,7,13,35] := by
  decide

end FlagExamples
