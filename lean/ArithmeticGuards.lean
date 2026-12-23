import OrthogonalComponents

/-! CXXXIV–CXXXV: exact cleared norm-volume and compatibility ledgers.
The metric determinant bound, Smith-index identity and polygon bound
are explicit input hypotheses, not derived from Euclidean geometry.
The quotient model works with supplied class representatives and an
equality-reflecting comparison, not a constructed finite lattice quotient. -/

namespace ArithmeticGuards

open GuardedTransformation TransformationAlgebra

/-- Finite product monotonicity for nonnegative integer eigenvalue
ledgers. The actual relative eigenvalues are not constructed. -/
def productTerms : List Nat → Nat
  | [] => 1
  | x :: xs => x * productTerms xs

theorem product_cap (xs : List Nat) (cap : Nat)
    (h : ∀ x, x ∈ xs → x ≤ cap) :
    productTerms xs ≤ cap ^ xs.length := by
  induction xs with
  | nil => simp [productTerms]
  | cons x xs ih =>
    have hx := h x (List.mem_cons.mpr (Or.inl rfl))
    have ht := ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    change x * productTerms xs ≤ cap ^ (xs.length + 1)
    rw [Nat.pow_succ]
    calc
      x * productTerms xs ≤ cap * cap ^ xs.length := Nat.mul_le_mul hx ht
      _ = cap ^ xs.length * cap := Nat.mul_comm _ _

theorem power_mono (a b : Nat) (h : a ≤ b) (m : Nat) :
    a ^ m ≤ b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simpa only [Nat.pow_succ] using Nat.mul_le_mul ih h

/-- Combine a supplied squared index identity and norm-volume cap.
All quantities are represented in common cleared nonnegative units. -/
theorem index_budget (q q0 sat image budget : Nat)
    (hindex : q0 ≤ q) (hdet : image = q*q*sat)
    (hcap : image ≤ budget) : q0*q0*sat ≤ budget := by
  calc
    q0*q0*sat ≤ q*q*sat := Nat.mul_le_mul (Nat.mul_le_mul hindex hindex) (Nat.le_refl sat)
    _ = image := hdet.symm
    _ ≤ budget := hcap

/-- A necessary polygon test in denominator-cleared form: if the
squared minimum index times the saturated determinant is bounded
by the volume budget, raise to the polygon degree. The polygon
bound is supplied, as is the cancellation of its denominator. -/
theorem polygon_filter (q q0 sat image budget poly m : Nat)
    (hindex : q0 ≤ q) (hdet : image = q*q*sat)
    (hcap : image ≤ budget) (hpoly : poly ≤ sat^m) :
    (q0*q0)^m * poly ≤ budget^m := by
  have hp := power_mono _ _ (index_budget q q0 sat image budget hindex hdet hcap) m
  rw [Nat.mul_pow] at hp
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) hpoly) hp

theorem polygon_rejection (q q0 sat image budget poly m : Nat)
    (hindex : q0 ≤ q) (hdet : image = q*q*sat)
    (hcap : image ≤ budget) (hpoly : poly ≤ sat^m)
    (reject : budget^m < (q0*q0)^m * poly) : False := by
  have h := polygon_filter q q0 sat image budget poly m hindex hdet hcap hpoly
  omega

/-- The concrete accepted index-six volume ledger and the unit
rank-two rejected budget from CXXXIV. -/
theorem volume_example : (6*6*4 : Nat) = 144 ∧
    (1*1 : Nat)^1 * 4 > 1^1 := by decide

/-- Pull every finite or infinite family of compatibility conditions
back through the supplied coefficient chart and canonical entry. -/
def Compatible {A I D : Type} (conditions : I → A → D)
    (zero : I → D) (x : A) : Prop :=
  ∀ i, conditions i x = zero i

theorem pulled_compatibility {S L A I D : Type}
    (entry : S → L) (chart : L → A)
    (conditions : I → A → D) (zero : I → D) (v : S) :
    Compatible (fun i s => conditions i (chart (entry s))) zero v ↔
      Compatible conditions zero (chart (entry v)) := Iff.rfl

/-- Kernel completeness of the supplied intersection parametrization.
No HNF computation or unimodular basis construction is formalized. -/
theorem intersection_complete {H S L A I D : Type}
    (inclusion : H → S) (entry : S → L) (chart : L → A)
    (conditions : I → A → D) (zero : I → D)
    (lands : ∀ h, Compatible conditions zero (chart (entry (inclusion h))))
    (covers : ∀ s, Compatible conditions zero (chart (entry s)) →
      ∃ h, inclusion h = s) (s : S) :
    Compatible conditions zero (chart (entry s)) ↔ ∃ h, inclusion h = s := by
  constructor
  · exact covers s
  · intro h
    obtain ⟨x, hx⟩ := h
    rw [← hx]
    exact lands x

/-- The induced class map is injective when the equality of ambient
classes reflects equality of the supplied stage representatives. -/
theorem quotient_map_injective {S Q A : Type}
    (representative : Q → S) (stageClass : S → Q)
    (ambientClass : S → A)
    (representativeSection : ∀ q, stageClass (representative q) = q)
    (reflects : ∀ x y, ambientClass x = ambientClass y →
      stageClass x = stageClass y)
    (u v : Q)
    (h : ambientClass (representative u) = ambientClass (representative v)) :
    u = v := by
  have hq := reflects _ _ h
  rw [representativeSection, representativeSection] at hq
  exact hq

/-- Successive positive integer index ledgers telescope as supplied
multipliers; actual quotient cardinality and divisibility in a
finite group are separate geometric/algebraic obligations. -/
def chainIndex (q : Nat) : List Nat → Nat
  | [] => q
  | k :: ks => chainIndex (q*k) ks

theorem chain_index_product (q : Nat) (ks : List Nat) :
    chainIndex q ks = q * productTerms ks := by
  induction ks generalizing q with
  | nil => simp [chainIndex, productTerms]
  | cons k ks ih =>
    simp only [chainIndex, productTerms, ih, Nat.mul_assoc]

theorem chain_square_ledger (q k d : Nat) :
    (q*k)*(q*k)*d = k*k*(q*q*d) := by
  simp only [Nat.mul_left_comm, Nat.mul_comm]

/-- Compatibility restriction preserves agreement without inferring
the output saturation index from an input index. -/
theorem arithmetic_restriction {H S L T : Type}
    (f : GuardedMap L T) (entry : S → L) (inclusion : H → S)
    (h : ∀ s, f.guard (entry s)) :
    thenMap (thenMap inclusion entry) f.reference =
      thenMap (thenMap inclusion entry) f.replacement :=
  further_restriction f entry inclusion h

theorem arithmetic_chain_example :
    chainIndex 1 [1, 2, 5] = 10 ∧ (10*10*1 : Nat) = 100 := by decide

/-! CXLV: congruence compatibility as a projected homogeneous kernel.
The actual integer matrix chart and HNF computation remain external. -/

theorem congruence_lift_iff {X I : Type} (value : X → I → Int)
    (modulus : I → Int) (x : X) :
    (∀ i, ∃ t : Int, value x i = modulus i * t) ↔
      ∃ slack : I → Int, ∀ i, value x i - modulus i * slack i = 0 := by
  constructor
  · intro h
    classical
    let slack : I → Int := fun i => Classical.choose (h i)
    refine ⟨slack, ?_⟩
    intro i
    have hi : value x i = modulus i * slack i := Classical.choose_spec (h i)
    omega
  · rintro ⟨slack, h⟩ i
    exact ⟨slack i, by have hi := h i; omega⟩

theorem congruence_slack_unique (m a b : Int) (hm : m ≠ 0)
    (h : m*a = m*b) : a = b := by
  have hz : m*(a-b) = 0 := by rw [Int.mul_sub, h]; omega
  have hdiff := (Int.mul_eq_zero.mp hz).resolve_left hm
  omega

/-- Cleared squared determinants for the index-two tilted example. -/
theorem parity_changes_split :
    (6*6 : Nat) ≥ 33 ∧ 7*7 < 4*33 ∧ 7*24-6*6 = 4*33 := by decide

/-! CXLVI: integer-cleared inverse-design inequalities.
The geometric identification of the destabilizing line, HNF count
and existence of an adapted integral basis are external. -/

theorem direction_index_lower_bound (a k m D : Nat)
    (hk : 1 ≤ k) (h : (k*k*a)*(k*k*a) < m*m*D) :
    a*a < m*m*D := by
  have hkk : 1 ≤ k*k := by
    simpa using Nat.mul_le_mul hk hk
  have ha : a ≤ k*k*a := by
    simpa using Nat.mul_le_mul hkk (Nat.le_refl a)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul ha ha) h

/-- Equality at the strict instability threshold does not split. -/
theorem strict_threshold_excludes_equality (a m D : Nat)
    (h : a*a = m*m*D) : ¬ a*a < m*m*D := by
  omega

theorem square_diagonal_threshold :
    ¬ ((2*2 : Nat) < 2*2*1) ∧ 2*2 < 3*3*1 := by decide

/-! CXLVII: minimal positive integer multipliers for a prescribed
complete flag. Quotient geometry and HNF classification are external. -/

/-- If a candidate next multiplier meets the stricter threshold
at a competing prefix, it also meets the greedy prefix threshold. -/
theorem greedy_next_lower_bound (a b g p h q : Nat)
    (hp : g ≤ p) (hq : 1 ≤ q) (strict : p*p*a < q*q*b)
    (least : ∀ t : Nat, 1 ≤ t → g*g*a < t*t*b → h ≤ t) :
    h ≤ q := by
  have hle := Nat.mul_le_mul (Nat.mul_le_mul hp hp) (Nat.le_refl a)
  exact least q hq (Nat.lt_of_le_of_lt hle strict)

theorem complete_flag_example :
    (4 : Nat) < 3*3 ∧ 3*3 < 4*4 ∧ 1*3*4 = 12 := by decide

/-! CXLVIII: eliminating the first-line multiplier in a partial flag.
The quotient metric and semistability predicates are supplied. -/

theorem partial_flag_first_multiplier (a D k q : Nat)
    (hk : 1 ≤ k) (h : (k*k*a)*(k*k*a) < q*q*D) :
    a*a < q*q*D :=
  direction_index_lower_bound a k q D hk h

theorem partial_flag_index_improvement (k q : Nat)
    (hk : 1 < k) (hq : 0 < q) : q < k*q := by
  have h := Nat.mul_lt_mul_of_pos_right hk hq
  simpa using h

theorem partial_flag_volume_example :
    ¬ ((4*4 : Nat) < 2*2*4) ∧ 4*4 < 3*3*4 ∧
    4*4 < 4*4*4 := by decide

/-! CXLIX: the next admissible block index is monotone in the
previous block's index. Admissibility (semistability) and
the geometric interpretation of the powers are supplied. -/
theorem block_greedy_lower_bound
    (a b r s g p h q : Nat) (admissible : Nat → Prop)
    (hp : g ≤ p) (hq : admissible q)
    (strict : (p*p*a)^s < (q*q*b)^r)
    (least : ∀ t : Nat, admissible t →
      (g*g*a)^s < (t*t*b)^r → h ≤ t) :
    h ≤ q := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul hp hp) (Nat.le_refl a)
  exact least q hq (Nat.lt_of_le_of_lt (power_mono _ _ hh s) strict)

/-- Across a block boundary each row residue is repeated once
per remaining column; this elementary ledger is not an HNF proof. -/
theorem block_residue_ledger (a b t : Nat) :
    a^t*b^t = (a*b)^t := by
  rw [Nat.mul_pow]

theorem mixed_block_example :
    (4*4 : Nat) < 4*4*4 ∧ 4*4*4 < (3*3)^2 ∧
      1*4*3 = 12 := by decide

/-! CL: integer-cleared stability threshold comparisons. The
root-lattice minor bound, form comparison, exterior decomposition
and completeness of the coordinate box are external. -/
theorem strict_stability_from_lower (lower actual full k n : Nat)
    (bound : lower ≤ actual) (strict : full^k < lower^n) :
    full^k < actual^n :=
  Nat.lt_of_lt_of_le strict (power_mono _ _ bound n)

theorem exterior_threshold_exclusion (coord bound n : Nat)
    (outside : bound < coord^n) (necessary : coord^n ≤ bound) :
    False := by omega

theorem root_rank_four_margin :
    (5 : Nat) < 2^4 ∧ 5^2 < 3^4 ∧ 5^3 < 4^4 := by decide

end ArithmeticGuards
