import ArithmeticFlagControl

/-! Upper triangular column Hermite charts. Rank two is classified
directly as a subgroup predicate containing positive axis multiples.
The general-rank residue count is a separate finite-choice theorem,
not a general-rank subgroup classification. -/

namespace HermiteClassification

open ArithmeticFlagControl

/-- An additive integral plane subgroup, expressed by its closure
under subtraction of any integral multiple of a member. -/
structure Plane where
  mem : Int → Int → Prop
  zero : mem 0 0
  subScaled : ∀ {x y u v : Int}, mem x y → mem u v →
    ∀ k : Int, mem (x-k*u) (y-k*v)

def spans (a b c x y : Int) : Prop :=
  ∃ u v : Int, x = a*u+b*v ∧ y = c*v

def Normal (a b c : Int) : Prop :=
  0 < a ∧ 0 < c ∧ 0 ≤ b ∧ b < a

/-- A positive integer in a predicate provides a least positive member. -/
theorem least_positive (P : Int → Prop) (h : ∃ t : Int, 0 < t ∧ P t) :
    ∃ a : Int, 0 < a ∧ P a ∧ ∀ t : Int, 0 < t → P t → a ≤ t := by
  obtain ⟨t, ht, hP⟩ := h
  have hc : (t.toNat : Int) = t := by omega
  obtain ⟨a, ha, least⟩ :=
    least_below (fun n : Nat => 0 < n ∧ P (n : Int)) t.toNat
      ⟨t.toNat, Nat.le_refl _, by omega, by simpa only [hc] using hP⟩
  refine ⟨(a : Int), by omega, ha.2, ?_⟩
  intro u hu hU
  have huc : (u.toNat : Int) = u := by omega
  have hle := least u.toNat ⟨by omega, by simpa only [huc] using hU⟩
  omega

/-- The least positive element of a subtraction-closed integer predicate
divides every member, including negative members. -/
theorem divides_member (P : Int → Prop) (a x : Int)
    (ha : 0 < a) (hP : P a) (hx : P x)
    (closed : ∀ u v, P u → P v → ∀ k : Int, P (u-k*v))
    (least : ∀ t : Int, 0 < t → P t → a ≤ t) :
    ∃ q : Int, x = a*q := by
  have h := Int.mul_ediv_add_emod x a
  have hlo := Int.emod_nonneg x (show a ≠ 0 by omega)
  have hhi := Int.emod_lt_of_pos x ha
  have hr := closed x a hx hP (x/a)
  have he : x-(x/a)*a = x%a := by
    rw [Int.mul_comm (x/a) a]
    omega
  rw [he] at hr
  have hz : x%a = 0 := by
    by_cases hpos : 0 < x%a
    · have hle := least _ hpos hr
      omega
    · omega
  exact ⟨x/a, by omega⟩

/-- Full rank is witnessed by positive axis multiples, not by an
assumed HNF. This constructs all three canonical entries. -/
theorem planar_exists (L : Plane)
    (axis₁ : ∃ a : Int, 0 < a ∧ L.mem a 0)
    (axis₂ : ∃ c : Int, 0 < c ∧ L.mem 0 c) :
    ∃ a b c : Int, Normal a b c ∧
      ∀ x y, L.mem x y ↔ spans a b c x y := by
  obtain ⟨a, ha, hA, leastA⟩ := least_positive (fun t => L.mem t 0) axis₁
  have vertical : ∃ c : Int, 0 < c ∧ ∃ x, L.mem x c := by
    obtain ⟨c, hc, hC⟩ := axis₂
    exact ⟨c, hc, 0, hC⟩
  obtain ⟨c, hc, ⟨b₀, hB⟩, leastC⟩ :=
    least_positive (fun t => ∃ x, L.mem x t) vertical
  let b := b₀%a
  have hb₁ : 0 ≤ b := Int.emod_nonneg _ (by omega)
  have hb₂ : b < a := Int.emod_lt_of_pos _ ha
  have hB' : L.mem b c := by
    have hh := L.subScaled hB hA (b₀/a)
    have hd := Int.mul_ediv_add_emod b₀ a
    have he : b₀-(b₀/a)*a = b := by
      change b₀-(b₀/a)*a = b₀%a
      rw [Int.mul_comm (b₀/a) a]
      omega
    simpa only [he, Int.mul_zero, Int.sub_zero] using hh
  refine ⟨a, b, c, ⟨ha,hc,hb₁,hb₂⟩, ?_⟩
  intro x y
  constructor
  · intro hm
    have closeV : ∀ u v : Int, (∃ x, L.mem x u) → (∃ x, L.mem x v) →
        ∀ k : Int, ∃ x, L.mem x (u-k*v) := by
      intro u v ⟨p,hp⟩ ⟨q,hq⟩ k
      exact ⟨p-k*q,L.subScaled hp hq k⟩
    obtain ⟨v,hv⟩ := divides_member (fun t => ∃ x, L.mem x t)
      c y hc ⟨b,hB'⟩ ⟨x,hm⟩ closeV leastC
    have hr := L.subScaled hm hB' v
    have hy : y-v*c = 0 := by
      rw [Int.mul_comm v c]
      omega
    rw [hy] at hr
    have closeA : ∀ u v : Int, L.mem u 0 → L.mem v 0 →
        ∀ k : Int, L.mem (u-k*v) 0 := by
      intro u v hu hv k
      simpa only [Int.mul_zero, Int.sub_zero] using L.subScaled hu hv k
    obtain ⟨u,hu⟩ := divides_member (fun t => L.mem t 0)
      a (x-v*b) ha hA hr closeA leastA
    refine ⟨u,v,?_,hv⟩
    rw [Int.mul_comm v b] at hu
    omega
  · rintro ⟨u,v,hx,hy⟩
    have h₁ := L.subScaled L.zero hA (-u)
    have h₂ := L.subScaled h₁ hB' (-v)
    have ex : 0-(-u)*a-(-v)*b = x := by grind
    have ey : 0-(-u)*0-(-v)*c = y := by grind
    rw [ex,ey] at h₂
    exact h₂

/-- A positive pivot cannot have a positive multiple smaller than itself. -/
theorem positive_multiple (a k : Int) (ha : 0 < a) (h : 0 < a*k) :
    a ≤ a*k := by
  have hk : 0 < k := by
    by_cases hp : 0 < k
    · exact hp
    · have hm := Int.mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ -k by omega)
      rw [Int.mul_neg] at hm
      omega
  have hm := Int.mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ k-1 by omega)
  rw [Int.mul_sub,Int.mul_one] at hm
  omega

/-- Two bounded residues differing by an integral pivot multiple coincide. -/
theorem residue_unique (a r s k : Int) (ha : 0 < a)
    (hr : 0 ≤ r ∧ r < a) (hs : 0 ≤ s ∧ s < a)
    (h : r = s+a*k) : r = s := by
  by_cases hp : 0 < a*k
  · have hh := positive_multiple a k ha hp
    omega
  · by_cases hn : a*k < 0
    · have hneg : 0 < a*(-k) := by rw [Int.mul_neg]; omega
      have hh := positive_multiple a (-k) ha hneg
      rw [Int.mul_neg] at hh
      omega
    · omega

/-- Distinct normalized planar charts cannot span the same subgroup. -/
theorem planar_unique (a b c d e f : Int)
    (hn : Normal a b c) (hm : Normal d e f)
    (same : ∀ x y, spans a b c x y ↔ spans d e f x y) :
    a=d ∧ b=e ∧ c=f := by
  rcases hn with ⟨ha,hc,hb,hba⟩
  rcases hm with ⟨hd,hf,he,hed⟩
  have A : spans a b c a 0 := ⟨1,0,by simp,by simp⟩
  have D : spans d e f d 0 := ⟨1,0,by simp,by simp⟩
  have B : spans a b c b c := ⟨0,1,by simp,by simp⟩
  have E : spans d e f e f := ⟨0,1,by simp,by simp⟩
  obtain ⟨u,v,hu,hv⟩ := (same a 0).mp A
  obtain ⟨u',v',hu',hv'⟩ := (same d 0).mpr D
  have vz : v=0 := by
    have hz : f*v=0 := hv.symm
    exact (Int.mul_eq_zero.mp hz).resolve_left (by omega)
  have vz' : v'=0 := by
    have hz : c*v'=0 := hv'.symm
    exact (Int.mul_eq_zero.mp hz).resolve_left (by omega)
  rw [vz,Int.mul_zero,Int.add_zero] at hu
  rw [vz',Int.mul_zero,Int.add_zero] at hu'
  have hda := positive_multiple d u hd (by omega)
  have had := positive_multiple a u' ha (by omega)
  have ad : a=d := by omega
  obtain ⟨p,q,hp,hq⟩ := (same b c).mp B
  obtain ⟨p',q',hp',hq'⟩ := (same e f).mpr E
  have hfc := positive_multiple f q hf (by omega)
  have hcf := positive_multiple c q' hc (by omega)
  have cf : c=f := by omega
  rw [← ad] at hp hed
  rw [← cf] at hq
  have hq1 : q=1 := by
    have hz : c*(q-1)=0 := by rw [Int.mul_sub,Int.mul_one]; omega
    have hz' := (Int.mul_eq_zero.mp hz).resolve_left (by omega)
    omega
  rw [hq1,Int.mul_one,Int.add_comm] at hp
  exact ⟨ad,residue_unique a b e p ha ⟨hb,hba⟩ ⟨he,hed⟩ hp,cf⟩

/-- Reduction by the last column and then by the first gives bounded
representatives of every coset, without assuming that H is diagonal. -/
theorem planar_labels (a b c x y : Int) (hn : Normal a b c) :
    ∃ r s : Int, (0 ≤ r ∧ r < a) ∧ (0 ≤ s ∧ s < c) ∧
      spans a b c (x-r) (y-s) := by
  rcases hn with ⟨ha,hc,_,_⟩
  let v := y/c
  let z := x-b*v
  refine ⟨z%a,y%c,⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ ha⟩,
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hc⟩,z/a,v,?_,?_⟩
  · have h := Int.mul_ediv_add_emod z a
    change x-z%a = a*(z/a)+b*v
    have hz : z = x-b*v := rfl
    omega
  · have h := Int.mul_ediv_add_emod y c
    change y-y%c = c*(y/c)
    omega

/-- No two different bounded representatives belong to the same coset. -/
theorem planar_label_unique (a b c r s r' s' : Int) (hn : Normal a b c)
    (hr : 0 ≤ r ∧ r < a) (hs : 0 ≤ s ∧ s < c)
    (hr' : 0 ≤ r' ∧ r' < a) (hs' : 0 ≤ s' ∧ s' < c)
    (h : spans a b c (r-r') (s-s')) : r=r' ∧ s=s' := by
  obtain ⟨ha,hc,_,_⟩ := hn
  obtain ⟨u,v,hu,hv⟩ := h
  have he : s=s'+c*v := by omega
  have hss := residue_unique c s s' v hc hs hs' he
  have hvz : v=0 := by
    have hz : c*v=0 := by omega
    exact (Int.mul_eq_zero.mp hz).resolve_left (by omega)
  rw [hvz,Int.mul_zero,Int.add_zero] at hu
  exact ⟨residue_unique a r r' u ha hr hr' (by omega),hss⟩

open ArithmeticGuards (productTerms)

/-- A list of radices specifies independently bounded residue slots.
Extend by all digits of a single slot for every previous choice. -/
def extendChoices (d : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | xs :: xss => (List.range d).map (fun x => x::xs) ++ extendChoices d xss

def choices : List Nat → List (List Nat)
  | [] => [[]]
  | d :: ds => extendChoices d (choices ds)

theorem extend_length (d : Nat) (xss : List (List Nat)) :
    (extendChoices d xss).length = d*xss.length := by
  induction xss with
  | nil => simp [extendChoices]
  | cons xs xss ih =>
    simp [extendChoices, ih, Nat.mul_succ, Nat.add_comm]

/-- Number of enumerated independent residue assignments. -/
theorem choices_length (ds : List Nat) :
    (choices ds).length = productTerms ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [choices, extend_length, ih, productTerms]

def Bounded : List Nat → List Nat → Prop
  | [], [] => True
  | d :: ds, x :: xs => x < d ∧ Bounded ds xs
  | _, _ => False

theorem mem_extend (d : Nat) (x : Nat) (xs : List Nat)
    (xss : List (List Nat)) :
    x::xs ∈ extendChoices d xss ↔ x < d ∧ xs ∈ xss := by
  induction xss with
  | nil => simp [extendChoices]
  | cons ys yss ih =>
    simp only [extendChoices, List.mem_append, List.mem_map, List.mem_range,
      List.cons.injEq, ih, List.mem_cons]
    constructor
    · rintro (⟨t,ht,he,hxs⟩ | ⟨hx,hxs⟩)
      · subst t
        exact ⟨ht,Or.inl hxs.symm⟩
      · exact ⟨hx,Or.inr hxs⟩
    · rintro ⟨hx,hxs | hxs⟩
      · exact Or.inl ⟨x,hx,rfl,hxs.symm⟩
      · exact Or.inr ⟨hx,hxs⟩

theorem nil_not_mem_extend (d : Nat) (xss : List (List Nat)) :
    [] ∉ extendChoices d xss := by
  induction xss with
  | nil => simp [extendChoices]
  | cons xs xss ih => simp [extendChoices, ih]

theorem choices_complete (ds xs : List Nat) :
    xs ∈ choices ds ↔ Bounded ds xs := by
  induction ds generalizing xs with
  | nil => cases xs <;> simp [choices,Bounded]
  | cons d ds ih =>
    cases xs with
    | nil => simp [choices,Bounded,nil_not_mem_extend]
    | cons x xs => simp only [choices,Bounded,mem_extend,ih]

/-- For a fixed triangular diagonal, row i has one residue per later
column, each with radix equal to its pivot. -/
def hnfRadices : List Nat → List Nat
  | [] => []
  | d :: ds => List.replicate ds.length d ++ hnfRadices ds

def hnfMultiplicity : List Nat → Nat
  | [] => 1
  | d :: ds => d^ds.length * hnfMultiplicity ds

theorem product_append (xs ys : List Nat) :
    productTerms (xs++ys) = productTerms xs * productTerms ys := by
  induction xs with
  | nil => simp [productTerms]
  | cons x xs ih => simp [productTerms,ih,Nat.mul_assoc]

theorem product_replicate (d n : Nat) :
    productTerms (List.replicate n d) = d^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,productTerms,ih,Nat.pow_succ,Nat.mul_comm]

theorem fixed_diagonal_count (ds : List Nat) :
    (choices (hnfRadices ds)).length = hnfMultiplicity ds := by
  rw [choices_length]
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [hnfRadices,hnfMultiplicity,product_append,product_replicate,ih]

/-- No repeated residue assignment is generated. -/
theorem extend_nodup (d : Nat) (xss : List (List Nat)) (h : xss.Nodup) :
    (extendChoices d xss).Nodup := by
  induction xss with
  | nil => simp [extendChoices]
  | cons xs xss ih =>
    obtain ⟨hnot,htail⟩ := List.nodup_cons.mp h
    change ((List.range d).map (fun x => x::xs) ++ extendChoices d xss).Nodup
    refine List.nodup_append.mpr ⟨?_,ih htail,?_⟩
    · change ((List.range d).map (fun x => x::xs)).Pairwise (fun a b => a ≠ b)
      rw [List.pairwise_map]
      have hr : (List.range d).Nodup := List.nodup_range
      change (List.range d).Pairwise (fun a b => a ≠ b) at hr
      apply List.Pairwise.imp _ hr
      intro x y hxy heq
      exact hxy (List.cons.inj heq).1
    · intro a ha b hb he
      subst b
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact hnot ((mem_extend d x xs xss).mp hb).2

theorem choices_nodup (ds : List Nat) : (choices ds).Nodup := by
  induction ds with
  | nil => simp [choices]
  | cons d ds ih => exact extend_nodup d (choices ds) ih

end HermiteClassification
