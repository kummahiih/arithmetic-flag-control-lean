import BlockHermiteCounting

/-! Exact-index enumeration of the recursive column Hermite charts.
The last pivot divides the specified index. Its column above the pivot
runs through the bounded coset labels of the preceding chart. -/

namespace IndexCharts

open GeneralHermite

theorem pivot_pos {n : Nat} (H : Chart n) (hn : Normal H) : 0 < pivotProduct H := by
  induction H with
  | empty => exact Nat.zero_lt_one
  | step H b a ih =>
    change Normal H ∧ bounded H b ∧ 0 < a at hn
    exact Nat.mul_pos (show 0 < a.toNat by omega) (ih hn.1)

private def pivots (q : Nat) : List Nat :=
  (List.range (q+1)).filter (fun d => decide (0 < d ∧ d ∣ q))

private theorem pivots_mem (d q : Nat) :
    d ∈ pivots q ↔ d ≤ q ∧ 0 < d ∧ d ∣ q := by
  simp only [pivots, List.mem_filter, List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq]

private def extend {n : Nat} (d : Nat) (xs : List (Chart n)) : List (Chart (n+1)) :=
  xs.flatMap fun H => (labels H).map fun b => Chart.step H b (d : Int)

private theorem extend_mem {n : Nat} (d : Nat) (xs : List (Chart n))
    (H : Chart n) (b : Vec n) (a : Int) :
    Chart.step H b a ∈ extend d xs ↔ H ∈ xs ∧ bounded H b ∧ (d : Int) = a := by
  simp only [extend, List.mem_flatMap, List.mem_map, Chart.step.injEq, labels_complete]
  constructor
  · rintro ⟨_, hx, _, hb, rfl, rfl, he⟩
    exact ⟨hx, hb, he⟩
  · rintro ⟨hx, hb, he⟩
    exact ⟨H, hx, b, hb, rfl, rfl, he⟩

/-- All rank-n charts with pivot product q. Rank zero contributes one
empty chart at index one. There are no charts at index zero. -/
def charts : (n q : Nat) → List (Chart n)
  | 0, q => if q = 1 then [.empty] else []
  | n+1, q => (pivots q).flatMap fun d => extend d (charts n (q/d))

theorem charts_mem {n : Nat} (q : Nat) (H : Chart n) :
    H ∈ charts n q ↔ Normal H ∧ pivotProduct H = q := by
  induction H generalizing q with
  | empty => by_cases h : q = 1 <;> simp [charts, Normal, pivotProduct, h, eq_comm]
  | @step n H b a ih =>
    simp only [charts, List.mem_flatMap, pivots_mem, extend_mem, ih, Normal, pivotProduct]
    constructor
    · rintro ⟨d, ⟨_, hd, hdiv⟩, ⟨hn, hp⟩, hb, rfl⟩
      exact ⟨⟨hn, hb, by omega⟩, by rw [Int.toNat_natCast, hp, Nat.mul_div_cancel' hdiv]⟩
    · rintro ⟨⟨hn, hb, ha⟩, rfl⟩
      have hd : 0 < a.toNat := by omega
      refine ⟨a.toNat, ⟨Nat.le_mul_of_pos_right _ (pivot_pos H hn), hd,
        Nat.dvd_mul_right _ _⟩, ⟨hn, (Nat.mul_div_cancel_left _ hd).symm⟩, hb, ?_⟩
      exact Int.toNat_of_nonneg (by omega)

private theorem extend_nodup {n : Nat} (d : Nat) (xs : List (Chart n))
    (hx : xs.Nodup) : (extend d xs).Nodup := by
  unfold extend List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro H _
    exact BlockHermiteCounting.map_injective_nodup _ _
      (fun _ _ h => (Chart.step.inj h).2.1) (labels_nodup H)
  · apply List.Pairwise.imp _ hx
    intro H K hne X hX Y hY he
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hX
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hY
    exact hne (Chart.step.inj he).1

theorem charts_nodup (n q : Nat) : (charts n q).Nodup := by
  induction n generalizing q with
  | zero => by_cases h : q = 1 <;> simp [charts, h]
  | succ n ih =>
    have hd : (pivots q).Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
    rw [charts]
    unfold List.Nodup
    apply List.pairwise_flatMap.mpr
    refine ⟨fun d _ => extend_nodup d _ (ih _), ?_⟩
    apply List.Pairwise.imp _ hd
    intro d e hne X hX Y hY he
    subst Y
    cases X with
    | step H b a =>
      have hd' := ((extend_mem d _ H b a).mp hX).2.2
      have he' := ((extend_mem e _ H b a).mp hY).2.2
      exact hne (Int.ofNat.inj (hd'.trans he'.symm))

end IndexCharts
