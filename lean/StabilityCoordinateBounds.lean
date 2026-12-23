import BlockHermiteCounting
import BlockQuotientMetric

/-! Exact denominator-cleared Cauchy--Schwarz and finite signed boxes.
The dual coordinate vectors and their pairing equations are supplied
certificates; construction from compound matrices is a separate task. -/

namespace StabilityCoordinateBounds

open BlockQuotientMetric
open BlockHermiteCounting (pairs mem_pairs pairs_length pairs_nodup map_injective_nodup)

theorem pairing_scale_left {I : Type} (axes : List I) (G : I → I → Int)
    (sym : ∀ i j, G i j=G j i) (x y : Vec I) (k : Int) :
    pairing axes G (scale k x) y=k*pairing axes G x y := by
  rw [pairing_symm axes G sym (scale k x) y,pairing_scale,
    pairing_symm axes G sym y x]

theorem pairing_sub_left {I : Type} (axes : List I) (G : I → I → Int)
    (sym : ∀ i j, G i j=G j i) (x y z : Vec I) :
    pairing axes G (sub x y) z=pairing axes G x z-pairing axes G y z := by
  rw [pairing_symm axes G sym (sub x y) z,pairing_sub,
    pairing_symm axes G sym z x,pairing_symm axes G sym z y]

/-- Apply positivity to C*x-B*y. This uses only integral vectors, so
no real square roots, division or real-vector PSD premise is needed. -/
theorem cauchy {I : Type} (axes : List I) (G : I → I → Int)
    (sym : ∀ i j, G i j=G j i)
    (psd : ∀ v, 0≤pairing axes G v v)
    (x y : Vec I) (hy : 0<pairing axes G y y) :
    pairing axes G x y * pairing axes G x y ≤
      pairing axes G x x * pairing axes G y y := by
  let a := pairing axes G x x
  let b := pairing axes G x y
  let c := pairing axes G y y
  have hn := psd (sub (scale c x) (scale b y))
  simp only [pairing_sub_left axes G sym,pairing_sub,
    pairing_scale_left axes G sym,pairing_scale,
    pairing_symm axes G sym y x] at hn
  change 0≤ c*(c*a-b*b)-b*(c*b-b*c) at hn
  have he : c*(c*a-b*b)-b*(c*b-b*c) = c*(a*c-b*b) := by
    have h₁ : c*a=a*c := Int.mul_comm _ _
    have h₂ : c*b=b*c := Int.mul_comm _ _
    rw [h₁,h₂,Int.sub_self,Int.mul_zero,Int.sub_zero]
  rw [he] at hn
  change b*b≤a*c
  by_cases h : b*b≤a*c
  · exact h
  · have hd : 0<b*b-a*c := by omega
    have hc : 0<c := hy
    have hh := Int.mul_pos hc hd
    rw [Int.mul_sub] at hh
    rw [Int.mul_sub] at hn
    omega

/-- A cleared dual column y obeys <x,y> = d*x_i and
s*<y,y> = d²*r. Cancel the common factor d². -/
theorem dual_coordinate {I : Type} (axes : List I) (G : I → I → Int)
    (sym : ∀ i j, G i j=G j i)
    (psd : ∀ v, 0≤pairing axes G v v)
    (x y : Vec I) (i : I) (d s r : Int)
    (hd : 0<d) (hs : 0<s) (hy : 0<pairing axes G y y)
    (evaluation : pairing axes G x y=d*x i)
    (diagonal : s*pairing axes G y y=d*d*r) :
    s*(x i*x i)≤pairing axes G x x*r := by
  have hc := cauchy axes G sym psd x y hy
  rw [evaluation] at hc
  have h := Int.mul_nonneg (show 0≤s by omega)
    (show 0≤pairing axes G x x*pairing axes G y y-(d*x i)*(d*x i) by omega)
  rw [Int.mul_sub] at h
  have ha : s*(pairing axes G x x*pairing axes G y y)=
      pairing axes G x x*(s*pairing axes G y y) := by ac_rfl
  rw [ha,diagonal] at h
  have hb : pairing axes G x x*(d*d*r)-s*((d*x i)*(d*x i)) =
      (d*d)*(pairing axes G x x*r-s*(x i*x i)) := by grind
  rw [hb] at h
  by_cases hn : s*(x i*x i)≤pairing axes G x x*r
  · exact hn
  · have hp := Int.mul_pos (Int.mul_pos hd hd)
      (show 0<s*(x i*x i)-pairing axes G x x*r by omega)
    rw [Int.mul_sub] at hp h
    omega

/-- Raise the coordinate bound and combine it with the cleared
n-th power volume threshold, including equality. Here Q is the
integer Gram norm, scale is the Gram denominator, and r/s is
the inverse diagonal of the integer Gram. -/
theorem coordinate_threshold (z s r Q scale Dnum Dden n k : Nat)
    (coord : s*(z*z)≤Q*r)
    (volume : Q^n*Dden^k≤Dnum^k*scale^n) :
    z^(2*n)*(s^n*Dden^k)≤Dnum^k*(scale*r)^n := by
  have h := ArithmeticGuards.power_mono _ _ coord n
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at h
  have hm := Nat.mul_le_mul_right (Dden^k) h
  have hv := Nat.mul_le_mul_right (r^n) volume
  rw [Nat.mul_pow]
  have hz : z^(2*n)=z^n*z^n := by
    rw [Nat.pow_mul]
    simp [Nat.pow_succ,Nat.mul_pow]
  rw [hz]
  calc
    z^n*z^n*(s^n*Dden^k) = s^n*(z^n*z^n)*Dden^k := by ac_rfl
    _ ≤ Q^n*r^n*Dden^k := hm
    _ = Q^n*Dden^k*r^n := by ac_rfl
    _ ≤ Dnum^k*scale^n*r^n := hv
    _ = Dnum^k*(scale^n*r^n) := by ac_rfl

/-- A certified floor-root upper endpoint cannot omit a coordinate
satisfying the threshold. This does not assume strict instability. -/
theorem radius_complete (z numerator denominator n radius : Nat)
    (necessary : z^(2*n)*denominator≤numerator)
    (next : numerator<(radius+1)^(2*n)*denominator) : z≤radius := by
  by_cases h : z≤radius
  · exact h
  · have he := ArithmeticGuards.power_mono (radius+1) z (by omega) (2*n)
    have hh := Nat.mul_le_mul_right denominator he
    omega

def interval (r : Nat) : List Int :=
  (List.range (2*r+1)).map (fun (j : Nat) => (j : Int)-(r : Int))

theorem interval_mem (r : Nat) (x : Int) :
    x∈interval r ↔ -(r : Int)≤x ∧ x≤(r : Int) := by
  unfold interval
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    have hh := List.mem_range.mp hj
    exact ⟨by omega,by omega⟩
  · rintro ⟨hl,hh⟩
    refine List.mem_map.mpr ⟨(x+(r : Int)).toNat,List.mem_range.mpr (by omega),?_⟩
    omega

theorem interval_nodup (r : Nat) : (interval r).Nodup := by
  unfold interval
  exact map_injective_nodup _ _ (by intro a b h; omega) List.nodup_range

theorem interval_length (r : Nat) : (interval r).length=2*r+1 := by
  simp [interval]

def Bounded : List Nat → List Int → Prop
  | [],[] => True
  | r::rs,x::xs => (-(r : Int)≤x ∧ x≤(r : Int)) ∧ Bounded rs xs
  | _,_ => False

def box : List Nat → List (List Int)
  | [] => [[]]
  | r::rs => (pairs (box rs) (interval r)).map (fun p => p.1::p.2)

theorem box_complete (rs : List Nat) (xs : List Int) :
    xs∈box rs ↔ Bounded rs xs := by
  induction rs generalizing xs with
  | nil => cases xs <;> simp [box,Bounded]
  | cons r rs ih =>
    cases xs with
    | nil => simp [box,Bounded]
    | cons x xs =>
      change x::xs∈(pairs (box rs) (interval r)).map (fun p => p.1::p.2) ↔
        (-(r : Int)≤x ∧ x≤(r : Int)) ∧ Bounded rs xs
      constructor
      · intro h
        obtain ⟨p,hp,he⟩ := List.mem_map.mp h
        have h₁ := (List.cons.inj he).1
        have h₂ := (List.cons.inj he).2
        have hp' := (mem_pairs (interval r) (box rs) p.1 p.2).mp hp
        rw [h₁,h₂] at hp'
        exact ⟨(interval_mem r x).mp hp'.1,(ih xs).mp hp'.2⟩
      · rintro ⟨hx,ht⟩
        exact List.mem_map.mpr ⟨(x,xs),(mem_pairs _ _ _ _).mpr
          ⟨(interval_mem r x).mpr hx,(ih xs).mpr ht⟩,rfl⟩

theorem box_nodup (rs : List Nat) : (box rs).Nodup := by
  induction rs with
  | nil => simp [box]
  | cons r rs ih =>
    change ((pairs (box rs) (interval r)).map (fun p => p.1::p.2)).Nodup
    apply map_injective_nodup
    · intro a b he
      exact Prod.ext (List.cons.inj he).1 (List.cons.inj he).2
    · exact pairs_nodup _ _ (interval_nodup r) ih

theorem box_length (rs : List Nat) :
    (box rs).length=ArithmeticGuards.productTerms (rs.map (fun r => 2*r+1)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [box,List.length_map,pairs_length,interval_length,ih,
      List.map_cons,ArithmeticGuards.productTerms,Nat.mul_comm]

/-- Check any decidable candidate predicate on a complete signed box.
Geometry proving that every genuine witness passes the predicate is
separate. -/
def search (rs : List Nat) (accept : List Int → Bool) : List (List Int) :=
  (box rs).filter accept

theorem search_complete (rs : List Nat) (accept : List Int → Bool) (x : List Int) :
    x∈search rs accept ↔ Bounded rs x ∧ accept x=true := by
  rw [search,List.mem_filter,box_complete]

theorem search_nodup (rs : List Nat) (accept : List Int → Bool) :
    (search rs accept).Nodup :=
  List.Nodup.sublist List.filter_sublist (box_nodup rs)

theorem search_empty_iff (rs : List Nat) (accept : List Int → Bool) :
    search rs accept=[] ↔ ¬∃ x, Bounded rs x ∧ accept x=true := by
  constructor
  · intro h ⟨x,hx⟩
    have hm := (search_complete rs accept x).mpr hx
    rw [h] at hm
    exact List.not_mem_nil hm
  · intro h
    cases he : search rs accept with
    | nil => rfl
    | cons x xs =>
      have hm : x∈search rs accept := by rw [he]; exact List.mem_cons_self
      exact False.elim (h ⟨x,(search_complete rs accept x).mp hm⟩)

end StabilityCoordinateBounds
