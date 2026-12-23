import IndexCharts

/-!
The recursive triangular span defines an additive subgroup. Its index is
the size of any transversal of the integral cosets. A finite cover by
cosets implies the positive-multiple hypothesis of the recursive Hermite
classification. These facts allow the chart enumeration to count actual
subgroups in integral coordinates.
-/

namespace ChartSubgroups

open GeneralHermite

variable {n : Nat}

private theorem submul_residual (x y b : Vec n) (r s t : Int) :
    submul n (submul n x t y) (r-t*s) b =
      submul n (submul n x r b) t (submul n y s b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Prod.ext (ih x.1 y.1 b.1) ?_
    change x.2-t*y.2-(r-t*s)*b.2 = x.2-r*b.2-t*(y.2-s*b.2)
    rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    omega

theorem spans_closed (H : Chart n) (x y : Vec n) (hx : spans H x)
    (hy : spans H y) (t : Int) : spans H (submul n x t y) := by
  induction H with
  | empty => trivial
  | @step n H b a ih =>
    obtain ⟨r,hr,hx⟩ := hx
    obtain ⟨s,hs,hy⟩ := hy
    refine ⟨r-t*s,?_,?_⟩
    · change x.2-t*y.2 = a*(r-t*s)
      rw [hr,hs,Int.mul_sub,Int.mul_left_comm a t s]
    · change spans H (submul n (submul n x.1 t y.1) (r-t*s) b)
      rw [submul_residual]
      exact ih _ _ hx hy

def subgroup (H : Chart n) : Subgroup n where
  mem := spans H
  zero_mem := spans_zero H
  closed := spans_closed H

/-- Merely covering the cosets allows repetitions. -/
def Cover (L : Subgroup n) (rs : List (Vec n)) : Prop :=
  ∀ x, ∃ r, r ∈ rs ∧ L.mem (submul n x 1 r)

/-- A transversal lists one vector of each coset, once. -/
structure Transversal (L : Subgroup n) (rs : List (Vec n)) : Prop where
  cover : Cover L rs
  nodup : rs.Nodup
  unique : ∀ r s, r ∈ rs → s ∈ rs → L.mem (submul n r 1 s) → r = s

def HasIndex (L : Subgroup n) (m : Nat) : Prop :=
  ∃ rs, Transversal L rs ∧ rs.length = m

private theorem cancel_rep (x y r : Vec n) :
    submul n (submul n x 1 r) 1 (submul n y 1 r) = submul n x 1 y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Prod.ext (ih x.1 y.1 r.1) ?_
    change x.2-1*r.2-1*(y.2-1*r.2) = x.2-1*y.2
    omega

private theorem same_rep {L : Subgroup n} {x y r : Vec n}
    (hx : L.mem (submul n x 1 r)) (hy : L.mem (submul n y 1 r)) :
    L.mem (submul n x 1 y) := by
  simpa only [cancel_rep] using L.closed _ _ hx hy 1

/-- A list of inequivalent cosets injects into any finite cover. -/
theorem transversal_le_cover {L : Subgroup n} {rs ss : List (Vec n)}
    (hr : Transversal L rs) (hs : Cover L ss) : rs.length ≤ ss.length := by
  let f := fun x => Classical.choose (hs x)
  have spec (x) : f x ∈ ss ∧ L.mem (submul n x 1 (f x)) := Classical.choose_spec (hs x)
  have inj : (rs.map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hr.nodup
    intro x y hx hy hne he
    have hm := (spec x).2
    rw [show f x = f y from he] at hm
    exact hne (hr.unique x y hx hy (same_rep hm (spec y).2))
  have sub : rs.map f ⊆ ss := by
    intro r hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    exact (spec x).1
  simpa using inj.length_le_of_subset sub

theorem index_unique {L : Subgroup n} {m q : Nat}
    (hm : HasIndex L m) (hq : HasIndex L q) : m = q := by
  obtain ⟨rs,hr,rfl⟩ := hm
  obtain ⟨ss,hs,rfl⟩ := hq
  exact Nat.le_antisymm (transversal_le_cover hr hs.cover) (transversal_le_cover hs hr.cover)

private def multiple (x : Vec n) (i : Int) := submul n (zero n) (-i) x

private theorem multiple_sub (x : Vec n) (i j : Int) :
    submul n (multiple x i) 1 (multiple x j) = multiple x (i-j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Prod.ext (ih x.1) ?_
    change 0-(-i)*x.2-1*(0-(-j)*x.2) = 0-(-(i-j))*x.2
    simp only [Int.neg_mul, Int.sub_mul]
    omega

/-- Among the first length + 1 multiples of x, two have the same
representative. Their difference gives a bounded positive multiple. -/
theorem cover_multiple {L : Subgroup n} {rs : List (Vec n)} (h : Cover L rs)
    (x : Vec n) :
    ∃ t : Int, 0 < t ∧ t ≤ rs.length ∧ L.mem (submul n (zero n) (-t) x) := by
  let f := fun i : Nat => Classical.choose (h (multiple x i))
  have spec (i : Nat) : f i ∈ rs ∧ L.mem (submul n (multiple x i) 1 (f i)) :=
    Classical.choose_spec (h (multiple x i))
  let is := List.range (rs.length+1)
  have sub : is.map f ⊆ rs := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact (spec i).1
  apply Classical.byContradiction
  intro hnot
  have excluded (i j : Nat) (hi : i ∈ is) (_hj : j ∈ is) (hgt : j < i)
      (he : f i = f j) : False := by
    have him := (spec i).2
    rw [he] at him
    have hz := same_rep him (spec j).2
    rw [multiple_sub] at hz
    have bound := List.mem_range.mp hi
    exact hnot ⟨(i : Int) - j, by omega, by omega, hz⟩
  have inj : (is.map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj hne he
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact excluded j i hj hi hlt he.symm
    · exact excluded i j hi hj hgt he
  have hle := inj.length_le_of_subset sub
  simp only [is,List.length_map,List.length_range] at hle
  omega

theorem full_of_cover {L : Subgroup n} {rs : List (Vec n)} (h : Cover L rs) :
    Full L := by
  intro x
  obtain ⟨t,ht,_,hm⟩ := cover_multiple h x
  exact ⟨t,ht,hm⟩

theorem full_iff_index (L : Subgroup n) : Full L ↔ ∃ m, HasIndex L m := by
  constructor
  · intro h
    obtain ⟨H,_,_,hnd,he,hc,hu⟩ := finite_transversal L h
    exact ⟨_,labels H,⟨hc,hnd,hu⟩,he⟩
  · rintro ⟨_,_,hr,_⟩
    exact full_of_cover hr.cover

/-- In particular, every normalized chart defines a finite-index subgroup. -/
theorem chart_index (H : Chart n) (hn : Normal H) :
    HasIndex (subgroup H) (pivotProduct H) := by
  refine ⟨labels H,⟨?_,labels_nodup H,?_⟩,quotient_count H⟩
  · intro x
    obtain ⟨r,hr,hm⟩ := label_exists H hn x
    exact ⟨r,(labels_complete H r).mpr hr,hm⟩
  · intro r s hr hs hm
    exact label_unique H hn r s ((labels_complete H r).mp hr) ((labels_complete H s).mp hs) hm

theorem subgroup_ext {L M : Subgroup n} (same : ∀ x, L.mem x ↔ M.mem x) :
    L = M := by
  cases L
  cases M
  rw [Subgroup.mk.injEq]
  exact funext fun x => propext (same x)

theorem chart_injective {H K : Chart n} (hH : Normal H) (hK : Normal K)
    (he : subgroup H = subgroup K) : H = K := by
  apply classification_unique H K hH hK
  intro x
  change (subgroup H).mem x ↔ (subgroup K).mem x
  rw [he]

/-- Every subgroup with a finite transversal of size m has a unique
normal chart, and its pivot product is exactly m. -/
theorem classified {L : Subgroup n} {m : Nat} (h : HasIndex L m) :
    ∃ H, Normal H ∧ pivotProduct H = m ∧ subgroup H = L ∧
      ∀ K, Normal K → subgroup K = L → K = H := by
  obtain ⟨H,hn,hs⟩ := classification_exists n L ((full_iff_index L).mpr ⟨m,h⟩)
  have he : subgroup H = L := subgroup_ext (fun x => (hs x).symm)
  subst L
  exact ⟨H,hn,index_unique (chart_index H hn) h,rfl,fun _ hk eq => chart_injective hk hn eq⟩

/-- Mapping an arbitrary duplicate-free list of normal charts to subgroups
does not identify any entries, even if some are isometric. -/
theorem subgroup_nodup {hs : List (Chart n)} (h : hs.Nodup)
    (hn : ∀ H, H ∈ hs → Normal H) : (hs.map subgroup).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ h
  intro H K hH hK hne he
  exact hne (chart_injective (hn H hH) (hn K hK) he)

/-- Transfer any chart count to the corresponding property of subgroups. -/
theorem count_transfer (P : Subgroup n → Prop) (m : Nat)
    (hs : List (Chart n)) (h : hs.Nodup)
    (spec : ∀ H, H ∈ hs ↔ Normal H ∧ pivotProduct H = m ∧ P (subgroup H)) :
    (hs.map subgroup).Nodup ∧ (hs.map subgroup).length = hs.length ∧
    ∀ L, L ∈ hs.map subgroup ↔ HasIndex L m ∧ P L := by
  refine ⟨subgroup_nodup h (fun H hH => ((spec H).mp hH).1),List.length_map _,?_⟩
  intro L
  constructor
  · intro hm
    obtain ⟨H,hH,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hn,rfl,hp⟩ := (spec H).mp hH
    exact ⟨chart_index H hn,hp⟩
  · rintro ⟨hi,hp⟩
    obtain ⟨H,hn,he,rfl,_⟩ := classified hi
    exact List.mem_map.mpr ⟨H,(spec H).mpr ⟨hn,he,hp⟩,rfl⟩

/-- The unrestricted enumeration counts distinct index-m subgroups. -/
theorem ordinary_subgroups (n m : Nat) :
    let hs := IndexCharts.charts n m
    (hs.map subgroup).Nodup ∧ (hs.map subgroup).length = hs.length ∧
      ∀ L, L ∈ hs.map subgroup ↔ HasIndex L m := by
  simpa only [and_true] using count_transfer (n := n) (fun _ => True) m _
    (IndexCharts.charts_nodup n m) (fun H => by simp only [IndexCharts.charts_mem,and_true])

end ChartSubgroups
