import Std.Tactic

/-!
Chapter CC. A root has no arrow from a missing to a selected label.
Positions in a word are zero-based. Only the first n values of w matter.
-/
namespace LatticeFiltration.FiltrationWords

variable {V : Type}

def Root (E : V → V → Prop) (X : V → Prop) : Prop :=
  ∀ u v, E u v → X v → X u

inductive Walk (E : V → V → Prop) : V → V → Prop where
  | stay (v : V) : Walk E v v
  | step {u v z : V} : E u v → Walk E v z → Walk E u z

/-- All solutions together determine exactly the reflexive reachability relation. -/
theorem recover (E : V → V → Prop) (u v : V) :
    Walk E u v ↔ ∀ X, Root E X → X v → X u := by
  constructor
  · intro path X closed
    induction path with
    | stay => exact fun hx => hx
    | step e _ ih => exact fun hx => closed _ _ e (ih hx)
  · intro h
    apply h (fun z => Walk E z v)
    · exact fun _ _ e p => Walk.step e p
    · exact Walk.stay v

def Adjacent (w : Nat → V) (n : Nat) (u v : V) : Prop :=
  ∃ i, i+1 < n ∧ w i = u ∧ w (i+1) = v

/-- The selected occurrences must form an initial interval, and conversely. -/
theorem word_cut (w : Nat → V) (X : V → Prop) (n : Nat) :
    Root (Adjacent w n) X ↔
    ∃ k ≤ n, ∀ i, i < n → (X (w i) ↔ i < k) := by
  constructor
  · induction n with
    | zero =>
      intro _
      exact ⟨0, Nat.le_refl _, fun i hi => by omega⟩
    | succ n ih =>
      intro h
      have shorter : Root (Adjacent w n) X := by
        rintro u v ⟨i, hi, hu, hv⟩
        exact h u v ⟨i, by omega, hu, hv⟩
      obtain ⟨k, hk, spec⟩ := ih shorter
      by_cases last : X (w n)
      · have full : k = n := by
          cases n with
          | zero => omega
          | succ t =>
            have prev : X (w t) :=
              h _ _ ⟨t, by omega, rfl, rfl⟩ last
            have hi := (spec t (by omega)).mp prev
            omega
        refine ⟨n+1, Nat.le_refl _, ?_⟩
        intro i hi
        by_cases e : i = n
        · subst i
          exact ⟨fun _ => hi, fun _ => last⟩
        · exact ⟨fun _ => hi, fun _ => (spec i (by omega)).mpr (by omega)⟩
      · refine ⟨k, by omega, ?_⟩
        intro i hi
        by_cases e : i = n
        · subst i
          exact ⟨fun hx => False.elim (last hx), fun lt => by omega⟩
        · exact spec i (by omega)
  · rintro ⟨k, _, spec⟩ u v ⟨i, hi, rfl, rfl⟩ hv
    have lt := (spec (i+1) hi).mp hv
    exact (spec i (by omega)).mpr (by omega)

/-- Count the stages below a label's first entry, including stage zero. -/
def absences (entry : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => absences entry n + if n < entry then 1 else 0

theorem absences_min (entry n : Nat) : absences entry n = min entry n := by
  induction n with
  | zero => simp [absences]
  | succ n ih =>
    rw [absences, ih]
    split <;> omega

/-- Giving every missing cell a private coordinate preserves the order
of entry after adding the common unit offset to the counts. -/
theorem lengths (a b top : Nat) (ha : a ≤ top) (hb : b ≤ top) :
    1 + absences a (top+1) ≤ 1 + absences b (top+1) ↔ a ≤ b := by
  rw [absences_min, absences_min]
  omega

end LatticeFiltration.FiltrationWords
