import ChartSubgroups

/-!
Theorem 7.1 in adapted integral coordinates. The kernel occupies the first
k coordinates, with d further coordinates. We enumerate actual normalized
column Hermite charts, allowing an arbitrary property of the kernel chart.
The choice of adapted basis and the geometric meaning of the kernel
predicate are external. No restriction is imposed on the complement.
-/

namespace AgreementLiftCount

open GeneralHermite BlockHermiteCounting
open IndexCharts (charts charts_mem charts_nodup pivot_pos)

variable {k d : Nat}

/-- Intersection with the kernel is computed by setting all tail
coordinates to zero. This statement concerns the actual integral span. -/
theorem kernel_intersection (H : Chart (k+d)) (h : Normal H) (x : Vec k) :
    spans H (joinVec d x (zero d)) ↔ spans (splitChart d H).left x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases H with
    | step H b a =>
      exact (spans_horizontal H b a h.2.2 (joinVec d x (zero d))).trans (ih H h.1)

private theorem submul_join (x x' : Vec k) (y y' : Vec d) (t : Int) :
    submul (k+d) (joinVec d x y) t (joinVec d x' y') =
      joinVec d (submul k x t x') (submul d y t y') := by
  induction d with
  | zero => rfl
  | succ d ih => exact Prod.ext (ih y.1 y'.1) rfl

/-- The right block gives the projected image. Every such vector
admits a lift regardless of the cross-block residues. -/
theorem quotient_image (A : Chart k) (B : Chart d) (C : Cross k d) (y : Vec d) :
    (∃ x, spans (joinChart A B C) (joinVec d x y)) ↔ spans B y := by
  induction B with
  | empty => exact ⟨fun _ => trivial, fun _ => ⟨zero k, spans_zero A⟩⟩
  | @step d B b a ih =>
    change (∃ x t, y.2 = a*t ∧ spans (joinChart A B C.1)
      (submul (k+d) (joinVec d x y.1) t (joinVec d C.2 b))) ↔
      ∃ t, y.2 = a*t ∧ spans B (submul d y.1 t b)
    constructor
    · rintro ⟨x,t,ht,hx⟩
      rw [submul_join] at hx
      exact ⟨t,ht,(ih C.1 _).mp ⟨_,hx⟩⟩
    · rintro ⟨t,ht,hy⟩
      obtain ⟨x,hx⟩ := (ih C.1 _).mpr hy
      refine ⟨submul k x (-t) C.2,t,ht,?_⟩
      rw [submul_join, show submul k (submul k x (-t) C.2) t C.2 = x by
        simpa using submul_undo k x C.2 (-t)]
      exact hx

/-- The determinant index factors at the selected cut. -/
theorem split_index (H : Chart (k+d)) :
    pivotProduct H = pivotProduct (splitChart d H).left *
      pivotProduct (splitChart d H).right := by
  exact (congrArg pivotProduct (join_split_chart d H)).symm.trans (pivot_join _ _ _)

private theorem split_normal (H : Chart (k+d)) (h : Normal H) :
    Normal (splitChart d H).left ∧ Normal (splitChart d H).right := by
  have hn := (normal_join (splitChart d H).left (splitChart d H).right
    (splitChart d H).cross).mp (by rwa [join_split_chart])
  exact ⟨hn.1,hn.2.1⟩

/-- For each index, list exactly the normalized charts satisfying P,
without duplicates. -/
structure Family {n : Nat} (P : Chart n → Prop) where
  rows : Nat → List (Chart n)
  mem : ∀ m H, H ∈ rows m ↔ Normal H ∧ pivotProduct H = m ∧ P H
  nodup : ∀ m, (rows m).Nodup

variable {P : Chart k → Prop}

def Family.count (X : Family P) (m : Nat) := (X.rows m).length

def divisors (m : Nat) : List Nat :=
  (List.range (m+1)).filter fun u => decide (0 < u ∧ u ∣ m)

theorem divisors_mem (m u : Nat) :
    u ∈ divisors m ↔ u ≤ m ∧ 0 < u ∧ u ∣ m := by
  simp [divisors, Nat.lt_succ_iff]

theorem divisors_nodup (m : Nat) : (divisors m).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

/-- One term of the convolution, with kernel index u and complement
index m/u. All bounded lifts of the two diagonal charts are included. -/
def fiber (X : Family P) (Y : Family (fun _ : Chart d => True)) (m u : Nat) :=
  allFibers (Y.rows (m/u)) (X.rows u)

theorem fiber_mem (X : Family P) (Y : Family (fun _ : Chart d => True))
    (m u : Nat) (H : Chart (k+d)) :
    H ∈ fiber X Y m u ↔ Normal H ∧ P (splitChart d H).left ∧
      pivotProduct (splitChart d H).left = u ∧
      pivotProduct (splitChart d H).right = m/u := by
  unfold fiber
  rw [allFibers_mem]
  constructor
  · rintro ⟨A,B,hA,hB,hH⟩
    obtain ⟨ha,hau,hp⟩ := (X.mem u A).mp hA
    obtain ⟨hb,hbu,_⟩ := (Y.mem _ B).mp hB
    obtain ⟨hn,hl,hr⟩ := (lifts_complete A B H ha hb).mp hH
    rw [hl,hr]
    exact ⟨hn,hp,hau,hbu⟩
  · rintro ⟨hn,hp,hl,hr⟩
    obtain ⟨ha,hb⟩ := split_normal (d := d) H hn
    exact ⟨_,_,(X.mem _ _).mpr ⟨ha,hl,hp⟩,(Y.mem _ _).mpr ⟨hb,hr,trivial⟩,
      (lifts_complete _ _ H ha hb).mpr ⟨hn,rfl,rfl⟩⟩

/-- Concatenating over divisors counts each ambient chart exactly once.
Distinct divisors label disjoint lists by the index of the left chart. -/
def extend (X : Family P) (Y : Family (fun _ : Chart d => True)) :
    Family (fun H : Chart (k+d) => P (splitChart d H).left) where
  rows m := (divisors m).flatMap (fiber X Y m)
  mem m H := by
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨u,hu,hH⟩
      obtain ⟨hn,hp,hl,hr⟩ := (fiber_mem X Y m u H).mp hH
      refine ⟨hn,?_,hp⟩
      rw [split_index (d := d) H,hl,hr]
      exact Nat.mul_div_cancel' ((divisors_mem m u).mp hu).2.2
    · rintro ⟨hn,he,hp⟩
      obtain ⟨ha,hb⟩ := split_normal (d := d) H hn
      subst m
      refine ⟨pivotProduct (splitChart d H).left,(divisors_mem _ _).mpr ?_,
        (fiber_mem X Y _ _ H).mpr ⟨hn,hp,rfl,?_⟩⟩
      · rw [split_index (d := d) H]
        exact ⟨Nat.le_mul_of_pos_right _ (pivot_pos _ hb),pivot_pos _ ha,Nat.dvd_mul_right _ _⟩
      · rw [split_index (d := d) H,Nat.mul_div_cancel_left _ (pivot_pos _ ha)]
  nodup m := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun u _ => allFibers_nodup _ _ (X.nodup u) (Y.nodup _),
      List.Pairwise.imp ?_ (divisors_nodup m)⟩
    intro u v huv H hH G hG he
    subst G
    exact huv (((fiber_mem X Y m u H).mp hH).2.2.1.symm.trans
      ((fiber_mem X Y m v H).mp hG).2.2.1)

/-- Equation (8), for complete families of kernel and complement charts. -/
theorem count_extend (X : Family P) (Y : Family (fun _ : Chart d => True)) (m : Nat) :
    (extend X Y).count m =
      ((divisors m).map fun u => X.count u * Y.count (m/u) * u^d).sum := by
  change ((divisors m).flatMap (fiber X Y m)).length = _
  rw [List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  unfold fiber Family.count
  rw [allFibers_length _ _ u (fun A hA => ((X.mem u A).mp hA).2.1)]
  ac_rfl

/-- Unrestricted enumeration by index, including the rank zero convention. -/
def ordinary (n : Nat) : Family (fun _ : Chart n => True) where
  rows := charts n
  mem m H := by simp only [charts_mem,and_true]
  nodup := charts_nodup n

/-- Two complete enumerations give the same answer even if their orders differ. -/
theorem Family.count_eq (X Y : Family P) (m : Nat) : X.count m = Y.count m := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (X.nodup m) (Y.nodup m)).mpr
  intro H
  rw [X.mem,Y.mem]

theorem ordinary_one (n : Nat) : (ordinary n).count 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Family.count_eq (ordinary (n+1)) (extend (ordinary n) (ordinary 1)) 1,
      count_extend,show divisors 1 = [1] by rfl]
    simp [ih,show (ordinary 1).count 1 = 1 by rfl]

/-- Selecting any decidable kernel predicate from all charts supplies
the certified input to the ambient count, even when it has gaps. -/
def selected (P : Chart k → Prop) [DecidablePred P] : Family P where
  rows m := ((ordinary k).rows m).filter fun A => decide (P A)
  mem m H := by
    simp only [List.mem_filter,(ordinary k).mem,decide_eq_true_eq,and_true,and_assoc]
  nodup m := List.Nodup.sublist List.filter_sublist ((ordinary k).nodup m)

/-- Theorem 7.1, equation (8). No complement counting hypothesis is needed. -/
theorem ambient_count (X : Family P) (d m : Nat) :
    (extend X (ordinary d)).count m =
      ((divisors m).map fun u => X.count u * (ordinary d).count (m/u) * u^d).sum :=
  count_extend X (ordinary d) m

/-- Specify the property on the actual kernel intersection as a set
of vectors, independently of any choice of its generators. -/
theorem ambient_mem (R : (Vec k → Prop) → Prop) (X : Family (fun A => R (spans A)))
    (d m : Nat) (H : Chart (k+d)) :
    H ∈ (extend X (ordinary d)).rows m ↔
      Normal H ∧ pivotProduct H = m ∧ R (fun x => spans H (joinVec d x (zero d))) := by
  rw [Family.mem]
  constructor
  · rintro ⟨hn,he,hp⟩
    refine ⟨hn,he,?_⟩
    rw [show (fun x => spans H (joinVec d x (zero d))) = spans (splitChart d H).left
      from funext fun x => propext (kernel_intersection H hn x)]
    exact hp
  · rintro ⟨hn,he,hp⟩
    rw [show (fun x => spans H (joinVec d x (zero d))) = spans (splitChart d H).left
      from funext fun x => propext (kernel_intersection H hn x)] at hp
    exact ⟨hn,he,hp⟩

/-- The diagonal lift of the kernel restriction with full complement.
Adjoining one free final coordinate repeats d times. -/
def splitLift (A : Chart k) : (d : Nat) → Chart (k+d)
  | 0 => A
  | d+1 => .step (splitLift A d) (zero (k+d)) 1

private theorem bounded_zero (A : Chart k) (h : Normal A) : bounded A (zero k) := by
  induction A with
  | empty => trivial
  | step H b a ih => exact ⟨ih h.1,Int.le_refl _,h.2.2⟩

theorem splitLift_spec (A : Chart k) (ha : Normal A) (d : Nat) :
    Normal (splitLift A d) ∧ pivotProduct (splitLift A d) = pivotProduct A ∧
    (splitChart d (splitLift A d)).left = A ∧
    ∀ x y, spans (splitLift A d) (joinVec d x y) ↔ spans A x := by
  induction d with
  | zero => exact ⟨ha,rfl,rfl,fun _ _ => Iff.rfl⟩
  | succ d ih =>
    obtain ⟨hn,he,hl,hs⟩ := ih
    refine ⟨⟨hn,bounded_zero _ hn,Int.zero_lt_one⟩,?_,hl,?_⟩
    · change 1 * pivotProduct (splitLift A d) = pivotProduct A
      rwa [Nat.one_mul]
    · intro x y
      change (∃ t, y.2 = 1*t ∧ spans (splitLift A d)
        (submul (k+d) (joinVec d x y.1) t (zero (k+d)))) ↔ spans A x
      simp only [submul_zero_right,Int.one_mul,hs,exists_eq_left']

/-- For every actual ambient candidate, the index of the controlled
intersection divides the ambient index and is at most that index. -/
theorem kernel_index (X : Family P) (d m : Nat) (H : Chart (k+d))
    (hH : H ∈ (extend X (ordinary d)).rows m) :
    ∃ u, u ∣ m ∧ u ≤ m ∧ (splitChart d H).left ∈ X.rows u := by
  obtain ⟨hn,he,hp⟩ := ((extend X (ordinary d)).mem m H).mp hH
  obtain ⟨ha,hb⟩ := split_normal (d := d) H hn
  subst m
  rw [split_index (d := d) H]
  exact ⟨_,Nat.dvd_mul_right _ _,Nat.le_mul_of_pos_right _ (pivot_pos _ hb),
    (X.mem _ _).mpr ⟨ha,rfl,hp⟩⟩

private theorem sum_at_last (f : Nat → Nat) (m : Nat) (hm : 0 < m)
    (hz : ∀ u, u < m → f u = 0) : ((divisors m).map f).sum = f m := by
  unfold divisors
  rw [List.range_succ,List.filter_append,List.map_append,List.sum_append]
  have zeroTerms : (((List.range m).filter fun u => decide (0 < u ∧ u ∣ m)).map f) =
      (((List.range m).filter fun u => decide (0 < u ∧ u ∣ m)).map fun _ => 0) :=
    List.map_congr_left fun u hu => hz u (List.mem_range.mp (List.mem_filter.mp hu).1)
  rw [zeroTerms,List.map_const',List.sum_replicate_nat]
  simp [hm]

/-- Equations (7) and (8) agree at the first positive kernel count.
The complete count forces positivity there, and every lower ambient
index is excluded by the actual intersection chart. -/
theorem ambient_minimum (X : Family P) (d m : Nat)
    (hpos : 0 < X.count m) (hleast : ∀ u, 0 < X.count u → m ≤ u) :
    (extend X (ordinary d)).count m = X.count m * m^d ∧
    0 < (extend X (ordinary d)).count m ∧
    ∀ b, 0 < (extend X (ordinary d)).count b → m ≤ b := by
  obtain ⟨A,hA⟩ := List.length_pos_iff_exists_mem.mp hpos
  obtain ⟨hn,he,hp⟩ := (X.mem m A).mp hA
  have hm : 0 < m := he ▸ pivot_pos _ hn
  have count : (extend X (ordinary d)).count m = X.count m * m^d := by
    rw [ambient_count, sum_at_last _ m hm]
    · rw [Nat.div_self hm,ordinary_one,Nat.mul_one]
    · intro u hu
      have hz := Nat.eq_zero_of_not_pos fun h => (Nat.not_le.mpr hu) (hleast u h)
      simp [hz]
  refine ⟨count, count.symm ▸ Nat.mul_pos hpos (Nat.pow_pos hm), ?_⟩
  intro b hb
  obtain ⟨H,hH⟩ := List.length_pos_iff_exists_mem.mp hb
  obtain ⟨u,_,hle,hu⟩ := kernel_index X d b H hH
  exact Nat.le_trans (hleast u (List.length_pos_of_mem hu)) hle

open ChartSubgroups

/-- A property of the unique normalized chart of an integral subgroup. -/
def Realizes (P : Chart k → Prop) (L : Subgroup k) : Prop :=
  ∃ A, Normal A ∧ subgroup A = L ∧ P A

theorem realizes_chart (A : Chart k) (ha : Normal A) :
    Realizes P (subgroup A) ↔ P A := by
  constructor
  · rintro ⟨B,hb,he,hp⟩
    rwa [← chart_injective hb ha he]
  · exact fun hp => ⟨A,ha,rfl,hp⟩

def Family.subgroups (X : Family P) (m : Nat) := (X.rows m).map subgroup

/-- Count subgroups via any of the certified enumerations above. -/
theorem Family.subgroups_spec (X : Family P) (m : Nat) :
    (X.subgroups m).Nodup ∧ (X.subgroups m).length = X.count m ∧
      ∀ L, L ∈ X.subgroups m ↔ HasIndex L m ∧ Realizes P L := by
  apply count_transfer (Realizes P) m (X.rows m) (X.nodup m)
  intro H
  rw [X.mem]
  by_cases hn : Normal H
  · rw [realizes_chart H hn]
  · simp [hn]

private theorem join_zero (k d : Nat) : joinVec d (zero k) (zero d) = zero (k+d) := by
  induction d with
  | zero => rfl
  | succ d ih => exact Prod.ext ih rfl

/-- Intersection with the kernel as an additive subgroup in kernel coordinates. -/
def meeting (d : Nat) (L : Subgroup (k+d)) : Subgroup k where
  mem x := L.mem (joinVec d x (zero d))
  zero_mem := by rw [join_zero]; exact L.zero_mem
  closed x y hx hy t := by
    have h := L.closed (joinVec d x (zero d)) (joinVec d y (zero d)) hx hy t
    rwa [submul_join,submul_zero_right] at h

theorem meeting_chart (H : Chart (k+d)) (hn : Normal H) :
    meeting d (subgroup H) = subgroup (splitChart d H).left :=
  subgroup_ext (kernel_intersection H hn)

/-- Equation (8) as a list of distinct integral subgroups. The predicate
applies to the actual intersection with the coordinate kernel. -/
theorem ambient_subgroups (X : Family P) (d m : Nat) :
    let rs := (extend X (ordinary d)).subgroups m
    rs.Nodup ∧ rs.length =
      ((divisors m).map fun u => X.count u * (ordinary d).count (m/u) * u^d).sum ∧
    ∀ L, L ∈ rs ↔ HasIndex L m ∧ Realizes P (meeting d L) := by
  obtain ⟨hnd,hc,hm⟩ := (extend X (ordinary d)).subgroups_spec m
  refine ⟨hnd,hc.trans (ambient_count X d m),?_⟩
  intro L
  rw [hm]
  by_cases hi : HasIndex L m
  · obtain ⟨H,hn,_,rfl,_⟩ := classified hi
    rw [realizes_chart H hn,meeting_chart H hn,
      realizes_chart _ (split_normal (d := d) H hn).1]
  · simp [hi]

end AgreementLiftCount
