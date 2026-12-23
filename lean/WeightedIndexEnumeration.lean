import ArithmeticFlagControl
import HermiteClassification

/-! Exact fixed-index factorization traversal. Guards and block counts are
supplied finite arithmetic functions. The divisor enumeration is a simple
reference model, not the optimized Python divisor generator. -/

namespace WeightedIndexEnumeration

open ArithmeticGuards (productTerms)

structure Block where
  accept : Nat → Nat → Bool
  count : Nat → Nat
  tailRank : Nat

def admissible (b : Block) (p q : Nat) : Prop :=
  0 < q ∧ b.accept p q = true ∧ 0 < b.count q

def Feasible : List Block → Nat → List Nat → Prop
  | [], _, [] => True
  | b::bs,p,q::qs => admissible b p q ∧ Feasible bs q qs
  | _,_,_ => False

def factor (b : Block) (q : Nat) : Nat := b.count q * q^b.tailRank

/-- All positive divisors satisfying the current block guard, with no
assumption of monotonicity in the candidate index. -/
def candidates (b : Block) (p m : Nat) : List Nat :=
  (List.range (m+1)).filter (fun q =>
    decide (0<q) && decide (q*(m/q)=m) && b.accept p q && decide (0<b.count q))

theorem candidates_mem (b : Block) (p m q : Nat) :
    q ∈ candidates b p m ↔ q≤m ∧ q*(m/q)=m ∧ admissible b p q := by
  simp only [candidates,List.mem_filter,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,admissible]
  constructor
  · rintro ⟨hl,⟨⟨hq,he⟩,ha⟩,hc⟩
    exact ⟨by omega,he,hq,ha,hc⟩
  · rintro ⟨hl,he,hq,ha,hc⟩
    exact ⟨by omega,⟨⟨hq,he⟩,ha⟩,hc⟩

theorem candidates_nodup (b : Block) (p m : Nat) :
    (candidates b p m).Nodup := by
  unfold candidates
  exact List.Nodup.sublist List.filter_sublist List.nodup_range

theorem feasible_product_pos (bs : List Block) (p : Nat) (qs : List Nat)
    (h : Feasible bs p qs) : 0<productTerms qs := by
  induction bs generalizing p qs with
  | nil =>
    cases qs with
    | nil => decide
    | cons q qs => exact False.elim h
  | cons b bs ih =>
    cases qs with
    | nil => exact False.elim h
    | cons q qs =>
      exact Nat.mul_pos h.1.1 (ih q qs h.2)

/-- Concatenate the branches, each with its own leading index. -/
def branches (f : Nat → List (List Nat)) : List Nat → List (List Nat)
  | [] => []
  | q::qs => (f q).map (fun tail => q::tail) ++ branches f qs

theorem branches_mem (f : Nat → List (List Nat)) (ds : List Nat) (q : Nat)
    (qs : List Nat) :
    q::qs ∈ branches f ds ↔ q∈ds ∧ qs∈f q := by
  induction ds with
  | nil => simp [branches]
  | cons d ds ih =>
    simp only [branches,List.mem_append,List.mem_map,List.cons.injEq,ih,List.mem_cons]
    constructor
    · rintro (⟨tail,ht,he,hqs⟩ | ⟨hd,hqs⟩)
      · subst d
        subst tail
        exact ⟨Or.inl rfl,ht⟩
      · exact ⟨Or.inr hd,hqs⟩
    · rintro ⟨hd,hqs⟩
      rcases hd with hd | hd
      · subst d
        exact Or.inl ⟨qs,hqs,rfl,rfl⟩
      · exact Or.inr ⟨hd,hqs⟩

theorem branches_nil (f : Nat → List (List Nat)) (ds : List Nat) :
    [] ∉ branches f ds := by
  induction ds with
  | nil => simp [branches]
  | cons d ds ih => simp [branches,ih]

theorem branches_nodup (f : Nat → List (List Nat)) (ds : List Nat)
    (hd : ds.Nodup) (hf : ∀ q, q∈ds → (f q).Nodup) :
    (branches f ds).Nodup := by
  induction ds with
  | nil => simp [branches]
  | cons d ds ih =>
    obtain ⟨hnot,htail⟩ := List.nodup_cons.mp hd
    change ((f d).map (fun t => d::t) ++ branches f ds).Nodup
    refine List.nodup_append.mpr ⟨?_,ih htail (fun q hq => hf q (List.mem_cons.mpr (Or.inr hq))),?_⟩
    · change ((f d).map (fun t => d::t)).Pairwise (fun a b => a≠b)
      rw [List.pairwise_map]
      have h := hf d List.mem_cons_self
      change (f d).Pairwise (fun a b => a≠b) at h
      apply List.Pairwise.imp _ h
      intro a b hab he
      exact hab (List.cons.inj he).2
    · intro a ha b hb he
      subst b
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      exact hnot ((branches_mem f ds d t).mp hb).1

def enumerate : List Block → Nat → Nat → List (List Nat)
  | [],_,m => if m=1 then [[]] else []
  | b::bs,p,m => branches (fun q => enumerate bs q (m/q)) (candidates b p m)

/-- Every feasible positive tuple of the prescribed product appears,
and every enumerated tuple has precisely that product. -/
theorem enumerate_complete (bs : List Block) (p m : Nat) (qs : List Nat) :
    qs ∈ enumerate bs p m ↔ Feasible bs p qs ∧ productTerms qs=m := by
  induction bs generalizing p m qs with
  | nil =>
    cases qs <;> by_cases h : m=1 <;> simp [enumerate,Feasible,productTerms,h,eq_comm]
  | cons b bs ih =>
    cases qs with
    | nil => simp [enumerate,Feasible,branches_nil]
    | cons q qs =>
      change q::qs ∈ branches (fun t => enumerate bs t (m/t)) (candidates b p m) ↔
        (admissible b p q ∧ Feasible bs q qs) ∧ q*productTerms qs=m
      rw [branches_mem,candidates_mem,ih]
      constructor
      · rintro ⟨⟨_,he,ha⟩,hf,ht⟩
        exact ⟨⟨ha,hf⟩,by rw [ht,he]⟩
      · rintro ⟨⟨ha,hf⟩,hm⟩
        have hp := feasible_product_pos bs q qs hf
        have hle : q≤m := by
          have hh := Nat.mul_le_mul_left q (show 1≤productTerms qs by omega)
          rw [Nat.mul_one,hm] at hh
          exact hh
        have ht : m/q=productTerms qs := by
          rw [← hm,Nat.mul_div_cancel_left _ ha.1]
        exact ⟨⟨hle,by rw [ht,hm],ha⟩,hf,ht.symm⟩

theorem enumerate_nodup (bs : List Block) (p m : Nat) :
    (enumerate bs p m).Nodup := by
  induction bs generalizing p m with
  | nil => by_cases h : m=1 <;> simp [enumerate,h]
  | cons b bs ih =>
    exact branches_nodup _ _ (candidates_nodup b p m) (fun q _ => ih q (m/q))

def weight : List Block → List Nat → Nat
  | [],[] => 1
  | b::bs,q::qs => factor b q * weight bs qs
  | _,_ => 0

def sumBy {X : Type} (f : X → Nat) : List X → Nat
  | [] => 0
  | x::xs => f x + sumBy f xs

theorem sum_append {X : Type} (f : X → Nat) (xs ys : List X) :
    sumBy f (xs++ys)=sumBy f xs+sumBy f ys := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih => simp only [List.cons_append,sumBy,ih,Nat.add_assoc]

theorem sum_map {X Y : Type} (f : Y → Nat) (g : X → Y) (xs : List X) :
    sumBy f (xs.map g)=sumBy (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,sumBy,ih]

theorem sum_scale {X : Type} (f : X → Nat) (xs : List X) (k : Nat) :
    sumBy (fun x => k*f x) xs=k*sumBy f xs := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih => simp only [sumBy,ih,Nat.mul_add]

theorem weighted_branches (b : Block) (bs : List Block) (f : Nat → List (List Nat))
    (ds : List Nat) :
    sumBy (weight (b::bs)) (branches f ds) =
      sumBy (fun q => factor b q * sumBy (weight bs) (f q)) ds := by
  induction ds with
  | nil => rfl
  | cons q ds ih =>
    simp only [branches,sum_append,sum_map,weight,sum_scale,ih,sumBy]

/-- The suffix recurrence computes a count without materializing tuples.
It depends on the suffix, remaining index and preceding index only. -/
def count : List Block → Nat → Nat → Nat
  | [],_,m => if m=1 then 1 else 0
  | b::bs,p,m => sumBy (fun q => factor b q * count bs q (m/q)) (candidates b p m)

theorem count_exact (bs : List Block) (p m : Nat) :
    count bs p m = sumBy (weight bs) (enumerate bs p m) := by
  induction bs generalizing p m with
  | nil => by_cases h : m=1 <;> simp [count,enumerate,h,sumBy,weight]
  | cons b bs ih =>
    change sumBy (fun q => factor b q * count bs q (m/q)) (candidates b p m) =
      sumBy (weight (b::bs)) (branches (fun q => enumerate bs q (m/q)) (candidates b p m))
    rw [weighted_branches]
    have he : (fun q => factor b q * count bs q (m/q)) =
        (fun q => factor b q * sumBy (weight bs) (enumerate bs q (m/q))) := by
      funext q
      rw [ih q (m/q)]
    rw [he]

/-- A zero count is genuinely empty in the reference recurrence;
a runtime budget exception is not represented by this theorem. -/
theorem weight_positive (bs : List Block) (p : Nat) (qs : List Nat)
    (h : Feasible bs p qs) : 0<weight bs qs := by
  induction bs generalizing p qs with
  | nil =>
    cases qs with
    | nil => decide
    | cons q qs => exact False.elim h
  | cons b bs ih =>
    cases qs with
    | nil => exact False.elim h
    | cons q qs =>
      exact Nat.mul_pos (Nat.mul_pos h.1.2.2 (Nat.pow_pos h.1.1)) (ih q qs h.2)

theorem positive_sum_member {X : Type} (f : X → Nat) (xs : List X) (x : X)
    (h : x∈xs) (hp : 0<f x) : 0<sumBy f xs := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons y ys ih =>
    change 0<f y+sumBy f ys
    rcases List.mem_cons.mp h with he | ht
    · rw [← he]; omega
    · have hh := ih ht
      omega

theorem count_nonzero_of_feasible (bs : List Block) (p m : Nat) (qs : List Nat)
    (h : Feasible bs p qs) (hm : productTerms qs=m) : 0<count bs p m := by
  rw [count_exact]
  exact positive_sum_member _ _ qs ((enumerate_complete bs p m qs).mpr ⟨h,hm⟩)
    (weight_positive bs p qs h)

theorem count_zero_iff (bs : List Block) (p m : Nat) :
    count bs p m=0 ↔ ¬ ∃ qs, Feasible bs p qs ∧ productTerms qs=m := by
  constructor
  · intro hz h
    obtain ⟨qs,hf,hm⟩ := h
    have hp := count_nonzero_of_feasible bs p m qs hf hm
    omega
  · intro h
    have he : enumerate bs p m=[] := by
      cases hl : enumerate bs p m with
      | nil => rfl
      | cons q qs =>
        have hm : q ∈ enumerate bs p m := by rw [hl]; exact List.mem_cons_self
        exact False.elim (h ⟨q,(enumerate_complete bs p m q).mp hm⟩)
    rw [count_exact,he]
    rfl

/-- At a feasible greedy minimum the only enumerated index tuple is
the greedy tuple. The lower-closed predicate correspondence is explicit. -/
theorem minimum_tuple_unique (bs : List Block) (ss : List ArithmeticFlagControl.Step)
    (bridge : ∀ p qs, Feasible bs p qs ↔ ArithmeticFlagControl.Feasible p ss qs)
    (p : Nat) (gs : List Nat)
    (hg : ArithmeticFlagControl.Greedy p ss gs)
    (qs : List Nat) (hm : qs ∈ enumerate bs p (productTerms gs)) :
    qs=gs := by
  have hf := (enumerate_complete bs p (productTerms gs) qs).mp hm
  have hd := ArithmeticFlagControl.greedy_dominates ss p p qs gs (Nat.le_refl p)
    ((bridge p qs).mp hf.1) hg
  have he := (ArithmeticFlagControl.ordered_product gs qs hd).2.2.2
  exact (he.mp hf.2.symm).symm

theorem minimum_count (bs : List Block) (ss : List ArithmeticFlagControl.Step)
    (bridge : ∀ p qs, Feasible bs p qs ↔ ArithmeticFlagControl.Feasible p ss qs)
    (p : Nat) (gs : List Nat) (hg : ArithmeticFlagControl.Greedy p ss gs) :
    count bs p (productTerms gs)=weight bs gs := by
  have hm : gs ∈ enumerate bs p (productTerms gs) :=
    (enumerate_complete bs p (productTerms gs) gs).mpr
      ⟨(bridge p gs).mpr (ArithmeticFlagControl.greedy_feasible ss p gs hg),rfl⟩
  have hn := enumerate_nodup bs p (productTerms gs)
  have he : enumerate bs p (productTerms gs)=[gs] := by
    cases hl : enumerate bs p (productTerms gs) with
    | nil => rw [hl] at hm; exact False.elim (List.not_mem_nil hm)
    | cons x xs =>
      have hx : x ∈ enumerate bs p (productTerms gs) := by
        rw [hl]; exact List.mem_cons_self
      have ex := minimum_tuple_unique bs ss bridge p gs hg x hx
      rw [hl] at hn
      have hnot := (List.nodup_cons.mp hn).1
      have ht : xs=[] := by
        cases hh : xs with
        | nil => rfl
        | cons y ys =>
          have hy : y ∈ xs := by rw [hh]; exact List.mem_cons_self
          have hym : y ∈ enumerate bs p (productTerms gs) := by
            rw [hl]
            exact List.mem_cons.mpr (Or.inr hy)
          have ey := minimum_tuple_unique bs ss bridge p gs hg y hym
          have eq : x=y := ex.trans ey.symm
          exact False.elim (hnot (eq.symm ▸ hy))
      rw [ex,ht]
  rw [count_exact,he]
  simp [sumBy]

/-- The arithmetic condition used by the greedy search: reducing the
previous index cannot remove an accepted next index. No monotonicity
in q or in the geometric count is assumed. -/
def LowerGuard (b : Block) : Prop :=
  ∀ g p q, g≤p → b.accept p q=true → b.accept g q=true

def asStep (b : Block) (h : LowerGuard b) : ArithmeticFlagControl.Step where
  accept := admissible b
  positive := fun _ _ hq => hq.1
  lower := by
    intro g p q hgp hq
    exact ⟨hq.1,h g p q hgp hq.2.1,hq.2.2⟩

theorem steps_bridge (bs : List Block)
    (h : ∀ b, b∈bs → LowerGuard b) :
    ∃ ss : List ArithmeticFlagControl.Step,
      ∀ p qs, Feasible bs p qs ↔ ArithmeticFlagControl.Feasible p ss qs := by
  induction bs with
  | nil =>
    refine ⟨[],?_⟩
    intro p qs
    cases qs <;> rfl
  | cons b bs ih =>
    have hb := h b List.mem_cons_self
    obtain ⟨ss,hs⟩ := ih (fun c hc => h c (List.mem_cons.mpr (Or.inr hc)))
    refine ⟨asStep b hb::ss,?_⟩
    intro p qs
    cases qs with
    | nil => rfl
    | cons q qs =>
      change (admissible b p q ∧ Feasible bs q qs) ↔
        (admissible b p q ∧ ArithmeticFlagControl.Feasible q ss qs)
      rw [hs q qs]

/-- Every feasible tuple gives a unique least index tuple, and the
weighted recurrence counts exactly its multiplicity at that product. -/
theorem greedy_count_optimum (bs : List Block)
    (h : ∀ b, b∈bs → LowerGuard b)
    (p : Nat) (qs : List Nat) (hf : Feasible bs p qs) :
    ∃ gs, Feasible bs p gs ∧
      (∀ cs, Feasible bs p cs → productTerms gs≤productTerms cs ∧
        (productTerms gs=productTerms cs ↔ gs=cs)) ∧
      count bs p (productTerms gs)=weight bs gs := by
  obtain ⟨ss,bridge⟩ := steps_bridge bs h
  obtain ⟨gs,hg,hgf,hop⟩ := ArithmeticFlagControl.global_optimum ss p qs ((bridge p qs).mp hf)
  refine ⟨gs,(bridge p gs).mpr hgf,?_,minimum_count bs ss bridge p gs hg⟩
  intro cs hc
  exact (hop cs ((bridge p cs).mp hc)).2

/-- Executable constructors corresponding to the first block and the
strict denominator-cleared adjacent slope comparison. -/
def firstBlock (c : Nat → Nat) (t : Nat) : Block :=
  ⟨fun _ _ => true,c,t⟩

def nextBlock (a b r s : Nat) (c : Nat → Nat) (t : Nat) : Block :=
  ⟨fun p q => decide ((p*p*a)^s < (q*q*b)^r),c,t⟩

theorem first_lower (c : Nat → Nat) (t : Nat) : LowerGuard (firstBlock c t) := by
  intro g p q hgp h
  rfl

theorem next_lower (a b r s : Nat) (c : Nat → Nat) (t : Nat) :
    LowerGuard (nextBlock a b r s c t) := by
  intro g p q hgp h
  change decide ((p*p*a)^s < (q*q*b)^r)=true at h
  change decide ((g*g*a)^s < (q*q*b)^r)=true
  have he := Nat.mul_le_mul (Nat.mul_le_mul hgp hgp) (Nat.le_refl a)
  exact decide_eq_true (Nat.lt_of_le_of_lt (ArithmeticGuards.power_mono _ _ he s) (of_decide_eq_true h))

end WeightedIndexEnumeration
