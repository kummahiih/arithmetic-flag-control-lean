import HermiteClassification

/-! Recursive upper triangular column Hermite charts. Coordinates are
nested products, adjoining the last coordinate at each step. Finite
index is witnessed by a positive multiple of every integral vector.
No matrix library or external normal form algorithm is assumed. -/

namespace GeneralHermite

open HermiteClassification

@[reducible] def Vec : Nat → Type
  | 0 => Unit
  | n+1 => Vec n × Int

def zero : (n : Nat) → Vec n
  | 0 => ()
  | n+1 => (zero n,0)

def submul : (n : Nat) → Vec n → Int → Vec n → Vec n
  | 0, _, _, _ => ()
  | n+1, x, k, y => (submul n x.1 k y.1,x.2-k*y.2)

theorem submul_zero (n : Nat) (x y : Vec n) :
    submul n x 0 y = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    change (submul n x.1 0 y.1,x.2-0*y.2) = x
    apply Prod.ext
    · exact ih x.1 y.1
    · simp

theorem submul_zero_right (n : Nat) (x : Vec n) (k : Int) :
    submul n x k (zero n) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    change (submul n x.1 k (zero n),x.2-k*0) = x
    apply Prod.ext
    · exact ih x.1
    · simp

theorem submul_self (n : Nat) (x : Vec n) :
    submul n x 1 x = zero n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (submul n x.1 1 x.1,x.2-1*x.2) = (zero n,0)
    apply Prod.ext
    · exact ih x.1
    · simp

theorem submul_undo (n : Nat) (x y : Vec n) (k : Int) :
    submul n (submul n x k y) (-k) y = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    change (submul n (submul n x.1 k y.1) (-k) y.1,
      x.2-k*y.2-(-k)*y.2) = x
    apply Prod.ext
    · exact ih x.1 y.1
    · simp only [Int.neg_mul]; omega

theorem submul_comm (n : Nat) (x y z : Vec n) (k l : Int) :
    submul n (submul n x k y) l z =
      submul n (submul n x l z) k y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (submul n (submul n x.1 k y.1) l z.1,x.2-k*y.2-l*z.2) =
      (submul n (submul n x.1 l z.1) k y.1,x.2-l*z.2-k*y.2)
    apply Prod.ext
    · exact ih x.1 y.1 z.1
    · omega

theorem submul_submul (n : Nat) (x y z : Vec n) :
    submul n x 1 (submul n y 1 z) =
      submul n (submul n x 1 y) (-1) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (submul n x.1 1 (submul n y.1 1 z.1),x.2-1*(y.2-1*z.2)) =
      (submul n (submul n x.1 1 y.1) (-1) z.1,x.2-1*y.2-(-1)*z.2)
    apply Prod.ext
    · exact ih x.1 y.1 z.1
    · omega

structure Subgroup (n : Nat) where
  mem : Vec n → Prop
  zero_mem : mem (zero n)
  closed : ∀ x y, mem x → mem y → ∀ k : Int, mem (submul n x k y)

/-- Every vector has a positive multiple in the subgroup. -/
def Full {n : Nat} (L : Subgroup n) : Prop :=
  ∀ x : Vec n, ∃ k : Int, 0 < k ∧ L.mem (submul n (zero n) (-k) x)

inductive Chart : Nat → Type
  | empty : Chart 0
  | step {n : Nat} (H : Chart n) (b : Vec n) (a : Int) : Chart (n+1)

def spans : {n : Nat} → Chart n → Vec n → Prop
  | 0, .empty, _ => True
  | n+1, .step H b a, x =>
      ∃ k : Int, x.2 = a*k ∧ spans H (submul n x.1 k b)

def bounded : {n : Nat} → Chart n → Vec n → Prop
  | 0, .empty, _ => True
  | _+1, .step H _ a, x => bounded H x.1 ∧ 0 ≤ x.2 ∧ x.2 < a

def Normal : {n : Nat} → Chart n → Prop
  | 0, .empty => True
  | _+1, .step H b a => Normal H ∧ bounded H b ∧ 0 < a

theorem spans_zero {n : Nat} (H : Chart n) : spans H (zero n) := by
  induction H with
  | empty => trivial
  | @step n H b a ih =>
    change ∃ k : Int, 0 = a*k ∧ spans H (submul n (zero n) k b)
    exact ⟨0,by simp,by rw [submul_zero]; exact ih⟩

theorem spans_column {n : Nat} (H : Chart n) (b : Vec n) (a : Int) :
    spans (.step H b a) (b,a) := by
  change ∃ k : Int, a=a*k ∧ spans H (submul n b k b)
  exact ⟨1,by simp,by rw [submul_self]; exact spans_zero H⟩

theorem spans_horizontal {n : Nat} (H : Chart n) (b : Vec n) (a : Int)
    (ha : 0 < a) (x : Vec n) :
    spans (.step H b a) (x,0) ↔ spans H x := by
  change (∃ k : Int, 0=a*k ∧ spans H (submul n x k b)) ↔ spans H x
  constructor
  · rintro ⟨k,hk,h⟩
    have hz : k=0 := (Int.mul_eq_zero.mp hk.symm).resolve_left (by omega)
    rw [hz,submul_zero] at h
    exact h
  · intro h
    exact ⟨0,by simp,by rw [submul_zero]; exact h⟩

/-- Euclidean division in the last coordinate, followed by recursion
on the preceding coordinates, produces a bounded coset representative. -/
theorem label_exists {n : Nat} (H : Chart n) (hn : Normal H) (x : Vec n) :
    ∃ r : Vec n, bounded H r ∧ spans H (submul n x 1 r) := by
  induction H with
  | empty => exact ⟨(),trivial,trivial⟩
  | @step n H b a ih =>
    change Normal H ∧ bounded H b ∧ 0 < a at hn
    obtain ⟨hH,hb,ha⟩ := hn
    let k := x.2/a
    let z := submul n x.1 k b
    obtain ⟨r,hr,hspan⟩ := ih hH z
    refine ⟨(r,x.2%a),⟨hr,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ ha⟩,?_⟩
    change ∃ t : Int, x.2-1*(x.2%a)=a*t ∧
      spans H (submul n (submul n x.1 1 r) t b)
    refine ⟨k,?_,?_⟩
    · have h := Int.mul_ediv_add_emod x.2 a
      change x.2-1*(x.2%a)=a*(x.2/a)
      omega
    · rw [submul_comm n x.1 r b 1 k]
      exact hspan

/-- Bounded labels in the same coset are identical. -/
theorem label_unique {n : Nat} (H : Chart n) (hn : Normal H)
    (x y : Vec n) (hx : bounded H x) (hy : bounded H y)
    (h : spans H (submul n x 1 y)) : x=y := by
  induction H with
  | empty => cases x; cases y; rfl
  | @step n H b a ih =>
    change Normal H ∧ bounded H b ∧ 0 < a at hn
    change bounded H x.1 ∧ 0 ≤ x.2 ∧ x.2<a at hx
    change bounded H y.1 ∧ 0 ≤ y.2 ∧ y.2<a at hy
    change ∃ k : Int, x.2-1*y.2=a*k ∧
      spans H (submul n (submul n x.1 1 y.1) k b) at h
    obtain ⟨k,hk,hs⟩ := h
    have he := residue_unique a x.2 y.2 k hn.2.2 hx.2 hy.2 (by omega)
    have hz : a*k=0 := by omega
    have hk0 : k=0 := (Int.mul_eq_zero.mp hz).resolve_left (by omega)
    rw [hk0,submul_zero] at hs
    exact Prod.ext (ih hn.1 x.1 y.1 hx.1 hy.1 hs) he

/-- The restriction to the horizontal coordinate hyperplane. -/
def horizontal {n : Nat} (L : Subgroup (n+1)) : Subgroup n where
  mem x := L.mem (x,0)
  zero_mem := L.zero_mem
  closed x y hx hy k := by
    have h := L.closed (x,0) (y,0) hx hy k
    change L.mem (submul n x k y,0-k*0) at h
    simpa only [Int.mul_zero,Int.sub_zero] using h

theorem horizontal_full {n : Nat} (L : Subgroup (n+1)) (h : Full L) :
    Full (horizontal L) := by
  intro x
  obtain ⟨k,hk,hm⟩ := h (x,0)
  refine ⟨k,hk,?_⟩
  change L.mem (submul n (zero n) (-k) x,0-(-k)*0) at hm
  change L.mem (submul n (zero n) (-k) x,0)
  simpa only [Int.mul_zero,Int.sub_zero] using hm

/-- General-rank existence by induction: choose the least positive
last-coordinate projection, reduce its lift by the preceding chart,
and adjoin the resulting canonical last column. -/
theorem classification_exists (n : Nat) (L : Subgroup n) (full : Full L) :
    ∃ H : Chart n, Normal H ∧ ∀ x, L.mem x ↔ spans H x := by
  induction n with
  | zero =>
    refine ⟨.empty,trivial,?_⟩
    intro x
    cases x
    exact ⟨fun _ => trivial,fun _ => L.zero_mem⟩
  | succ n ih =>
    obtain ⟨H,hH,bridge⟩ := ih (horizontal L) (horizontal_full L full)
    let P : Int → Prop := fun t => ∃ x : Vec n, L.mem (x,t)
    have positive : ∃ t, 0 < t ∧ P t := by
      obtain ⟨k,hk,hm⟩ := full (zero n,1)
      change L.mem (submul n (zero n) (-k) (zero n),0-(-k)*1) at hm
      refine ⟨k,hk,submul n (zero n) (-k) (zero n),?_⟩
      have he : 0-(-k)*1=k := by omega
      rw [he] at hm
      exact hm
    obtain ⟨a,ha,⟨b₀,hb₀⟩,least⟩ := least_positive P positive
    obtain ⟨b,hb,hres⟩ := label_exists H hH b₀
    have hr : L.mem (submul n b₀ 1 b,0) := (bridge _).mpr hres
    have hb' : L.mem (b,a) := by
      have h := L.closed (b₀,a) (submul n b₀ 1 b,0) hb₀ hr 1
      change L.mem (submul n b₀ 1 (submul n b₀ 1 b),a-1*0) at h
      rw [submul_submul,submul_self] at h
      have he : submul n (zero n) (-1) b = b := by
        have h' := submul_undo n b b 1
        rw [submul_self] at h'
        exact h'
      simpa only [he,Int.mul_zero,Int.sub_zero] using h
    have closeP : ∀ u v, P u → P v → ∀ k : Int, P (u-k*v) := by
      intro u v ⟨x,hx⟩ ⟨y,hy⟩ k
      exact ⟨submul n x k y,L.closed (x,u) (y,v) hx hy k⟩
    refine ⟨.step H b a,⟨hH,hb,ha⟩,?_⟩
    intro x
    constructor
    · intro hx
      obtain ⟨k,hk⟩ := divides_member P a x.2 ha ⟨b,hb'⟩ ⟨x.1,hx⟩ closeP least
      have h := L.closed x (b,a) hx hb' k
      change L.mem (submul n x.1 k b,x.2-k*a) at h
      have hz : x.2-k*a=0 := by rw [Int.mul_comm k a]; omega
      rw [hz] at h
      exact ⟨k,hk,(bridge _).mp h⟩
    · rintro ⟨k,hk,hs⟩
      have h := (bridge _).mpr hs
      have hm := L.closed (submul n x.1 k b,0) (b,a) h hb' (-k)
      change L.mem (submul n (submul n x.1 k b) (-k) b,0-(-k)*a) at hm
      rw [submul_undo] at hm
      have he : 0-(-k)*a=x.2 := by rw [Int.neg_mul,Int.mul_comm k a]; omega
      rw [he] at hm
      exact hm

/-- The normalized chart is unique, not just its pivot sequence. -/
theorem classification_unique {n : Nat} (H K : Chart n)
    (hH : Normal H) (hK : Normal K)
    (same : ∀ x, spans H x ↔ spans K x) : H=K := by
  induction H with
  | empty => cases K; rfl
  | @step n H b a ih =>
    cases K with
    | step K c d =>
      change Normal H ∧ bounded H b ∧ 0<a at hH
      change Normal K ∧ bounded K c ∧ 0<d at hK
      obtain ⟨k,hk,hs⟩ := (same (b,a)).mp (spans_column H b a)
      obtain ⟨l,hl,ht⟩ := (same (c,d)).mpr (spans_column K c d)
      have hk' : a=d*k := hk
      have hl' : d=a*l := hl
      have hle := positive_multiple d k hK.2.2 (by omega)
      have hge := positive_multiple a l hH.2.2 (by omega)
      have ad : a=d := by omega
      have base : H=K := ih K hH.1 hK.1 (fun x =>
        (spans_horizontal H b a hH.2.2 x).symm.trans
          ((same (x,0)).trans (spans_horizontal K c d hK.2.2 x)))
      have k1 : k=1 := by
        have hz : d*(k-1)=0 := by rw [Int.mul_sub,Int.mul_one]; omega
        have hh := (Int.mul_eq_zero.mp hz).resolve_left (show d≠0 by omega)
        omega
      change spans K (submul n b k c) at hs
      rw [k1] at hs
      have bc : b=c := label_unique K hK.1 b c (base ▸ hH.2.1) hK.2.1 hs
      cases base
      cases bc
      cases ad
      rfl

/-- Enumerate one bounded last coordinate for each prefix label. -/
def extendLabels {n : Nat} (a : Int) : List (Vec n) → List (Vec (n+1))
  | [] => []
  | x :: xs => List.append (α := Vec (n+1)) ((List.range a.toNat).map (fun (t : Nat) => ((x,(t : Int)) : Vec (n+1)))) (extendLabels a xs)

def labels : {n : Nat} → Chart n → List (Vec n)
  | 0, .empty => [()]
  | _+1, .step H _ a => extendLabels a (labels H)

theorem mem_extendLabels {n : Nat} (a : Int) (x : Vec n) (t : Int)
    (xs : List (Vec n)) :
    (x,t) ∈ extendLabels a xs ↔ x ∈ xs ∧ 0 ≤ t ∧ t < a := by
  induction xs with
  | nil =>
    change (x,t) ∈ ([] : List (Vec (n+1))) ↔ x ∈ ([] : List (Vec n)) ∧ 0 ≤ t ∧ t < a
    exact ⟨fun h => False.elim (List.not_mem_nil h),fun h => False.elim (List.not_mem_nil h.1)⟩
  | cons y ys ih =>
    change (x,t) ∈ ((List.range a.toNat).map (fun (j : Nat) => (y,(j : Int))) ++
      (extendLabels a ys : List (Vec n × Int))) ↔
      x ∈ y::ys ∧ 0 ≤ t ∧ t < a
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨j,hj,he⟩ := List.mem_map.mp h
        have hx : y=x := congrArg Prod.fst he
        have ht : (j : Int)=t := congrArg Prod.snd he
        have hj' : j<a.toNat := List.mem_range.mp hj
        refine ⟨List.mem_cons.mpr (Or.inl hx.symm),?_,?_⟩
        · rw [← ht]; omega
        · rw [← ht]; omega
      · obtain ⟨hx,hlo,hhi⟩ := ih.mp h
        exact ⟨List.mem_cons.mpr (Or.inr hx),hlo,hhi⟩
    · rintro ⟨hx,hlo,hhi⟩
      rcases List.mem_cons.mp hx with hx | hx
      · apply List.mem_append.mpr
        apply Or.inl
        apply List.mem_map.mpr
        refine ⟨t.toNat,List.mem_range.mpr (by omega),?_⟩
        apply Prod.ext hx.symm
        change (t.toNat : Int)=t
        omega
      · exact List.mem_append.mpr (Or.inr (ih.mpr ⟨hx,hlo,hhi⟩))

theorem labels_complete {n : Nat} (H : Chart n) (x : Vec n) :
    x ∈ labels H ↔ bounded H x := by
  induction H with
  | empty =>
    cases x
    change () ∈ ([()] : List (Vec 0)) ↔ True
    exact ⟨fun _ => trivial,fun _ => List.mem_cons_self⟩
  | @step n H b a ih =>
    change (x.1,x.2) ∈ extendLabels a (labels H) ↔
      bounded H x.1 ∧ 0 ≤ x.2 ∧ x.2<a
    rw [mem_extendLabels,ih]

theorem extendLabels_length {n : Nat} (a : Int) (xs : List (Vec n)) :
    (extendLabels a xs).length = a.toNat * xs.length := by
  induction xs with
  | nil => simp [extendLabels]
  | cons x xs ih => simp [extendLabels,ih,Nat.mul_succ,Nat.add_comm]

theorem extendLabels_nodup {n : Nat} (a : Int) (xs : List (Vec n))
    (h : xs.Nodup) : (extendLabels a xs).Nodup := by
  induction xs with
  | nil => simp [extendLabels]
  | cons x xs ih =>
    obtain ⟨hnot,htail⟩ := List.nodup_cons.mp h
    change (List.append (α := Vec (n+1)) ((List.range a.toNat).map (fun (t : Nat) => ((x,(t : Int)) : Vec (n+1)))) (extendLabels a xs)).Nodup
    refine List.nodup_append.mpr ⟨?_,ih htail,?_⟩
    · change ((List.range a.toNat).map (fun (t : Nat) => ((x,(t : Int)) : Vec (n+1)))).Pairwise
        (fun u v => u ≠ v)
      rw [List.pairwise_map]
      have hr : (List.range a.toNat).Nodup := List.nodup_range
      change (List.range a.toNat).Pairwise (fun i j => i ≠ j) at hr
      apply List.Pairwise.imp _ hr
      intro i j hij he
      have hh : (i : Int) = (j : Int) := congrArg Prod.snd he
      exact hij (Int.ofNat.inj hh)
    · intro u hu v hv he
      subst v
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
      exact hnot ((mem_extendLabels a x (t : Int) xs).mp hv).1

theorem labels_nodup {n : Nat} (H : Chart n) : (labels H).Nodup := by
  induction H with
  | empty =>
    change ([()] : List (Vec 0)).Nodup
    exact List.nodup_cons.mpr ⟨List.not_mem_nil,List.Pairwise.nil⟩
  | @step n H b a ih => exact extendLabels_nodup a (labels H) ih

/-- Product of positive diagonal pivots: the absolute determinant
of the represented triangular matrix, expressed recursively.
The identification with a general matrix determinant is external. -/
def pivotProduct : {n : Nat} → Chart n → Nat
  | 0, .empty => 1
  | _+1, .step H _ a => a.toNat * pivotProduct H

theorem quotient_count {n : Nat} (H : Chart n) :
    (labels H).length = pivotProduct H := by
  induction H with
  | empty => rfl
  | @step n H b a ih =>
    change (extendLabels a (labels H)).length = a.toNat * pivotProduct H
    rw [extendLabels_length (n := n) a (labels H), ih]

/-- Every coset of a classified subgroup meets the finite transversal
exactly once; its length is the triangular pivot product. -/
theorem finite_transversal {n : Nat} (L : Subgroup n) (full : Full L) :
    ∃ H : Chart n, Normal H ∧ (∀ x, L.mem x ↔ spans H x) ∧
      (labels H).Nodup ∧ (labels H).length = pivotProduct H ∧
      (∀ x, ∃ r, r ∈ labels H ∧ L.mem (submul n x 1 r)) ∧
      (∀ r s, r ∈ labels H → s ∈ labels H →
        L.mem (submul n r 1 s) → r=s) := by
  obtain ⟨H,hn,bridge⟩ := classification_exists n L full
  refine ⟨H,hn,bridge,labels_nodup H,quotient_count H,?_,?_⟩
  · intro x
    obtain ⟨r,hr,hm⟩ := label_exists H hn x
    exact ⟨r,(labels_complete H r).mpr hr,(bridge _).mpr hm⟩
  · intro r s hr hs hm
    exact label_unique H hn r s ((labels_complete H r).mp hr)
      ((labels_complete H s).mp hs) ((bridge _).mp hm)

open ArithmeticGuards (productTerms)

/-- For a fixed leading diagonal block and k later columns, each
leading row supplies k independent residues modulo its pivot. -/
def crossRadices (k : Nat) : List Nat → List Nat
  | [] => []
  | d :: ds => List.replicate k d ++ crossRadices k ds

theorem cross_product (k : Nat) (ds : List Nat) :
    productTerms (crossRadices k ds) = (productTerms ds)^k := by
  induction ds with
  | nil => simp [crossRadices,productTerms]
  | cons d ds ih =>
    simp only [crossRadices,product_append,product_replicate,ih,productTerms,Nat.mul_pow]

theorem cross_residue_count (k : Nat) (ds : List Nat) :
    (choices (crossRadices k ds)).length = (productTerms ds)^k := by
  rw [choices_length,cross_product]

end GeneralHermite
