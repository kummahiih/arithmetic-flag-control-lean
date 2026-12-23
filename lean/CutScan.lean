import Std.Data.HashMap.Lemmas
import CategoryEquation

/-! Legal cuts of a finite word. Positions are zero-based. The endpoint
of the last occurrence at position i is i+1. Both passes are executable
folds, and only positions below n are read. -/

namespace CutScan

variable {V : Type}

open CategoryEquation

/-- Selecting whole labels gives exactly the prefix at a legal cut.
No hypothesis about labels outside the word is needed. -/
theorem legal_iff_selection {w : Nat → V} {n k : Nat} :
    LegalCut w n k ↔ k ≤ n ∧ ∃ P : V → Prop, ∀ i, i < n → (P (w i) ↔ i < k) := by
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, fun v => ∃ j, j < k ∧ w j = v, ?_⟩
    intro i hi
    constructor
    · rintro ⟨j, hj, he⟩
      exact Nat.lt_of_not_ge (fun hki => h j i hj hki hi he)
    · exact fun h => ⟨i, h, rfl⟩
  · rintro ⟨hk, P, hP⟩
    refine ⟨hk, ?_⟩
    intro i j hi hj hjn he
    have h := (hP i (by omega)).mpr hi
    rw [he] at h
    exact Nat.not_lt_of_ge hj ((hP j hjn).mp h)

/-- Second pass. The accumulator holds the furthest endpoint so far
and the emitted cuts in reverse order, starting with the empty prefix. -/
def run (w : Nat → V) (last : V → Nat) (k : Nat) : Nat × List Nat :=
  (List.range k).foldl (fun s i =>
    let r := max s.1 (last (w i))
    (r, if r = i+1 then (i+1) :: s.2 else s.2)) (0, [0])

theorem reach_le (w : Nat → V) (last : V → Nat) (k b : Nat) :
    (run w last k).1 ≤ b ↔ ∀ i, i < k → last (w i) ≤ b := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    simp only [run, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Nat.max_le] at *
    rw [ih]
    constructor
    · rintro ⟨h, hk⟩ i hi
      by_cases he : i = k
      · exact he.symm ▸ hk
      · exact h i (by omega)
    · exact fun h => ⟨fun i hi => h i (by omega), h k (by omega)⟩

private theorem emitted (w : Nat → V) (last : V → Nat) (k : Nat) :
    (run w last k).2.reverse =
      (List.range (k+1)).filter (fun i => (run w last i).1 == i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ (n := k+1), List.filter_append, ← ih]
    by_cases h : (run w last (k+1)).1 = k+1
    · simp only [List.filter_cons, beq_iff_eq, h, ite_true, List.filter_nil]
      simp only [run, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        at h ⊢
      rw [ite_eq_left h, List.reverse_cons]
    · simp only [List.filter_cons, beq_iff_eq, ite_eq_right h, List.filter_nil, List.append_nil]
      simp only [run, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        at h ⊢
      rw [ite_eq_right h]

variable [BEq V] [Hashable V]

/-- First pass. The table keeps the most recent endpoint per letter. -/
def table (w : Nat → V) (n : Nat) : Std.HashMap V Nat :=
  (List.range n).foldl (fun t i => t.insert (w i) (i+1)) ∅

def lastPos (w : Nat → V) (n : Nat) (v : V) : Nat := (table w n).getD v 0

def cuts (w : Nat → V) (n : Nat) : List Nat :=
  let t := table w n
  (run w (fun v => t.getD v 0) n).2.reverse

theorem cuts_increasing (w : Nat → V) (n : Nat) :
    (cuts w n).Pairwise (· < ·) := by
  change (run w (lastPos w n) n).2.reverse.Pairwise (· < ·)
  rw [emitted]
  exact List.Pairwise.filter _ List.pairwise_lt_range

variable [LawfulBEq V]

theorem last_le (w : Nat → V) (n : Nat) (v : V) (b : Nat) :
    lastPos w n v ≤ b ↔ ∀ j, j < n → w j = v → j < b := by
  induction n with
  | zero => simp [lastPos, table]
  | succ n ih =>
    simp only [lastPos, table, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Std.HashMap.getD_insert] at *
    by_cases he : w n = v
    · rw [ite_eq_left (beq_iff_eq.mpr he)]
      exact ⟨fun h j hj _ => by omega, fun h => h n (by omega) he⟩
    · rw [ite_eq_right (mt beq_iff_eq.mp he), ih]
      constructor
      · intro h j hj hje
        have : j ≠ n := fun e => he (e ▸ hje)
        exact h j (by omega) hje
      · exact fun h j hj => h j (by omega)

/-- The running maximum always reaches the current prefix length.
It reaches strictly farther precisely when some label crosses the cut. -/
theorem legal_iff_reach (w : Nat → V) (n k : Nat) :
    LegalCut w n k ↔ k ≤ n ∧ (run w (lastPos w n) k).1 = k := by
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, Nat.le_antisymm ((reach_le ..).mpr ?_) ?_⟩
    · intro i hi
      apply (last_le ..).mpr
      exact fun j hj he => Nat.lt_of_not_ge (fun hki => h i j hi hki hj he.symm)
    · cases k with
      | zero => exact Nat.zero_le _
      | succ i =>
        have r := (reach_le w (lastPos w n) (i+1) _).mp (Nat.le_refl _) i (by omega)
        exact (last_le ..).mp r i hk rfl
  · rintro ⟨hk, he⟩
    refine ⟨hk, ?_⟩
    intro i j hi hj hjn hij
    have h := (reach_le ..).mp (Nat.le_of_eq he) i hi
    exact Nat.not_lt_of_ge hj ((last_le ..).mp h j hjn hij.symm)

/-- The two passes emit exactly the legal cuts, including both endpoints. -/
theorem mem_cuts (w : Nat → V) (n k : Nat) : k ∈ cuts w n ↔ LegalCut w n k := by
  change k ∈ (run w (lastPos w n) n).2.reverse ↔ _
  rw [emitted, List.mem_filter, List.mem_range, Nat.lt_add_one_iff,
    beq_iff_eq, legal_iff_reach]

/-- Each earlier legal cut omits at least one label in every longer prefix.
The witness is exactly the first letter beyond the earlier cut. -/
theorem distinct_stages (w : Nat → V) (n i j : Nat)
    (hi : i ∈ cuts w n) (hj : j ∈ cuts w n) (hlt : i < j) :
    (∀ v, Letters w i v → Letters w j v) ∧
    (¬ Letters w i (w i) ∧ Letters w j (w i)) := by
  obtain ⟨_, legal⟩ := (mem_cuts w n i).mp hi
  have hjn := ((mem_cuts w n j).mp hj).1
  refine ⟨?_, ?_, ⟨i, hlt, rfl⟩⟩
  · rintro v ⟨p, hp, he⟩
    exact ⟨p, by omega, he⟩
  · rintro ⟨p, hp, he⟩
    exact legal p i hp (Nat.le_refl _) (by omega) he

/-- On a covering word the emitted prefixes solve the flat equation exactly. -/
theorem roots_iff_cuts (w : Nat → V) (n : Nat) (cover : Covers w n) (S : V → Prop) :
    P S - (P S - H w n) = Z ↔ ∃ k ∈ cuts w n, S = Letters w k := by
  simp only [roots_iff_legal_cuts w n cover S, mem_cuts]

end CutScan
