import ArithmeticGuards

/-! Finite greedy optimization for positive integral block indices.
The geometric admissibility predicate and the correspondence with HNF
blocks are external. In particular admissibility need not be upward
closed in the candidate index. -/

namespace ArithmeticFlagControl

open ArithmeticGuards

structure Step where
  accept : Nat → Nat → Prop
  positive : ∀ p q, accept p q → 0 < q
  lower : ∀ {g p q}, g ≤ p → accept p q → accept g q

def Feasible : Nat → List Step → List Nat → Prop
  | _, [], [] => True
  | p, s :: ss, q :: qs => s.accept p q ∧ Feasible q ss qs
  | _, _, _ => False

def Greedy : Nat → List Step → List Nat → Prop
  | _, [], [] => True
  | p, s :: ss, q :: qs =>
    s.accept p q ∧ (∀ t, s.accept p t → q ≤ t) ∧ Greedy q ss qs
  | _, _, _ => False

def PositiveLE : List Nat → List Nat → Prop
  | [], [] => True
  | x :: xs, y :: ys => 0 < x ∧ x ≤ y ∧ PositiveLE xs ys
  | _, _ => False

/-- Bounded search has a least witness, without an upward-closure assumption. -/
theorem least_below (P : Nat → Prop) (n : Nat)
    (hn : ∃ q, q ≤ n ∧ P q) :
    ∃ g, P g ∧ ∀ t, P t → g ≤ t := by
  classical
  induction n with
  | zero =>
    obtain ⟨q, hq, hP⟩ := hn
    have he : q = 0 := by omega
    subst q
    exact ⟨0, hP, fun t _ => Nat.zero_le t⟩
  | succ n ih =>
    by_cases h : ∃ q, q ≤ n ∧ P q
    · exact ih h
    · obtain ⟨q, hq, hP⟩ := hn
      have hnot : ¬ q ≤ n := fun hq' => h ⟨q, hq', hP⟩
      have he : q = n + 1 := by omega
      refine ⟨q, hP, ?_⟩
      intro t ht
      by_cases hqt : q ≤ t
      · exact hqt
      · have ht' : t ≤ n := by omega
        exact False.elim (h ⟨t, ht', ht⟩)

/-- Any feasible continuation guarantees a greedy continuation even if
the admissible indices of a block have gaps. -/
theorem greedy_exists (ss : List Step) (p g : Nat) (qs : List Nat)
    (hgp : g ≤ p) (h : Feasible p ss qs) :
    ∃ gs, Greedy g ss gs := by
  induction ss generalizing p g qs with
  | nil => exact ⟨[], trivial⟩
  | cons s ss ih =>
    cases qs with
    | nil => exact False.elim h
    | cons q qs =>
      change s.accept p q ∧ Feasible q ss qs at h
      have candidate := s.lower hgp h.1
      obtain ⟨a, ha, least⟩ :=
        least_below (s.accept g) q ⟨q, Nat.le_refl q, candidate⟩
      obtain ⟨rest, hrest⟩ := ih q a qs (least q candidate) h.2
      exact ⟨a :: rest, ha, least, hrest⟩

/-- Global induction: every greedy component is positive and is no
larger than the corresponding component of every feasible continuation. -/
theorem greedy_dominates (ss : List Step) (p g : Nat)
    (qs gs : List Nat) (hgp : g ≤ p)
    (h : Feasible p ss qs) (hg : Greedy g ss gs) :
    PositiveLE gs qs := by
  induction ss generalizing p g qs gs with
  | nil =>
    cases qs with
    | nil =>
      cases gs with
      | nil => trivial
      | cons a rest => exact False.elim hg
    | cons q qs => exact False.elim h
  | cons s ss ih =>
    cases qs with
    | nil => exact False.elim h
    | cons q qs =>
      cases gs with
      | nil => exact False.elim hg
      | cons a rest =>
        change s.accept p q ∧ Feasible q ss qs at h
        change s.accept g a ∧ (∀ t, s.accept g t → a ≤ t) ∧
          Greedy a ss rest at hg
        have ha : a ≤ q := hg.2.1 q (s.lower hgp h.1)
        exact ⟨s.positive g a hg.1, ha, ih q a qs rest ha h.2 hg.2.2⟩

/-- Strictness of a positive finite product: equality of products
forces equality of every ordered component. -/
theorem ordered_product (xs ys : List Nat) (h : PositiveLE xs ys) :
    0 < productTerms xs ∧ 0 < productTerms ys ∧
    productTerms xs ≤ productTerms ys ∧
    (productTerms xs = productTerms ys ↔ xs = ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [productTerms]
    | cons y ys => exact False.elim h
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y ys =>
      change 0 < x ∧ x ≤ y ∧ PositiveLE xs ys at h
      obtain ⟨hx, hxy, ht⟩ := h
      obtain ⟨hp, hq, hle, heq⟩ := ih ys ht
      have hy : 0 < y := Nat.lt_of_lt_of_le hx hxy
      change 0 < x * productTerms xs ∧ 0 < y * productTerms ys ∧
        x * productTerms xs ≤ y * productTerms ys ∧
        (x * productTerms xs = y * productTerms ys ↔ x :: xs = y :: ys)
      refine ⟨Nat.mul_pos hx hp, Nat.mul_pos hy hq, Nat.mul_le_mul hxy hle, ?_⟩
      constructor
      · intro he
        have hxy' : x = y := by
          by_cases hs : x = y
          · exact hs
          · have hs' : x < y := by omega
            have hh := Nat.mul_lt_mul_of_pos_right hs' hq
            have hm := Nat.mul_le_mul (Nat.le_refl x) hle
            omega
        subst y
        have htail : productTerms xs = productTerms ys := by
          by_cases hsame : productTerms xs = productTerms ys
          · exact hsame
          · have hlt : productTerms xs < productTerms ys := by omega
            have hh := Nat.mul_lt_mul_of_pos_left hlt hx
            omega
        rw [heq.mp htail]
      · intro hsame
        cases hsame
        rfl

theorem greedy_feasible (ss : List Step) (p : Nat) (gs : List Nat)
    (h : Greedy p ss gs) : Feasible p ss gs := by
  induction ss generalizing p gs with
  | nil =>
    cases gs with
    | nil => trivial
    | cons a rest => exact False.elim h
  | cons s ss ih =>
    cases gs with
    | nil => exact False.elim h
    | cons a rest =>
      change s.accept p a ∧ (∀ t, s.accept p t → a ≤ t) ∧
        Greedy a ss rest at h
      exact ⟨h.1, ih a rest h.2.2⟩

/-- Global minimum and uniqueness of the index sequence, not of its
geometric realizations. -/
theorem global_optimum (ss : List Step) (p : Nat) (qs : List Nat)
    (h : Feasible p ss qs) :
    ∃ gs, Greedy p ss gs ∧ Feasible p ss gs ∧
      ∀ cs, Feasible p ss cs →
        PositiveLE gs cs ∧ productTerms gs ≤ productTerms cs ∧
        (productTerms gs = productTerms cs ↔ gs = cs) := by
  obtain ⟨gs, hg⟩ := greedy_exists ss p p qs (Nat.le_refl p) h
  refine ⟨gs, hg, greedy_feasible ss p gs hg, ?_⟩
  intro cs hc
  have hd := greedy_dominates ss p p cs gs (Nat.le_refl p) hc hg
  have hp := ordered_product gs cs hd
  exact ⟨hd, hp.2.2.1, hp.2.2.2⟩

/-- First block: independent of the preceding dummy index. -/
def firstStep (admissible : Nat → Prop) : Step where
  accept := fun _ q => 0 < q ∧ admissible q
  positive := fun _ _ h => h.1
  lower := fun _ h => h

/-- An adjacent strict normalized covolume comparison, with supplied
block-admissibility predicate and common denominator-cleared data. -/
def blockStep (a b r s : Nat) (admissible : Nat → Prop) : Step where
  accept := fun p q => 0 < q ∧ admissible q ∧
    (p*p*a)^s < (q*q*b)^r
  positive := fun _ _ h => h.1
  lower := by
    intro g p q hp h
    have hh := Nat.mul_le_mul (Nat.mul_le_mul hp hp) (Nat.le_refl a)
    exact ⟨h.1, h.2.1, Nat.lt_of_le_of_lt (power_mono _ _ hh s) h.2.2⟩

end ArithmeticFlagControl
