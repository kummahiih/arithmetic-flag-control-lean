import WeightedFlagCertificate

/-! Denominator-cleared quotient metrics on arbitrary finite coordinate
charts. Orthogonal residual certificates are checked algebraically;
the existence of rational projections from invertible Gram matrices
is a separate matrix-inverse construction. -/

namespace BlockQuotientMetric

open OrthogonalComponents (sumTerms sumTerms_zero)
open WeightedFlagCertificate (sum_add sum_smul combo)

abbrev Vec (I : Type) := I → Int

def add {I : Type} (x y : Vec I) : Vec I := fun i => x i+y i
def scale {I : Type} (d : Int) (x : Vec I) : Vec I := fun i => d*x i
def sub {I : Type} (x y : Vec I) : Vec I := fun i => x i-y i
def zero {I : Type} : Vec I := fun _ => 0

def pairing {I : Type} (axes : List I) (G : I → I → Int)
    (x y : Vec I) : Int :=
  sumTerms (fun i => sumTerms (fun j => x i * G i j * y j) axes) axes

theorem sum_swap {I J : Type} (xs : List I) (ys : List J)
    (f : I → J → Int) :
    sumTerms (fun i => sumTerms (f i) ys) xs =
      sumTerms (fun j => sumTerms (fun i => f i j) xs) ys := by
  induction xs with
  | nil =>
    change 0 = sumTerms (fun _ => 0) ys
    exact (sumTerms_zero _ _ (fun _ _ => rfl)).symm
  | cons i xs ih =>
    change sumTerms (f i) ys + sumTerms (fun u => sumTerms (f u) ys) xs =
      sumTerms (fun j => f i j + sumTerms (fun u => f u j) xs) ys
    rw [sum_add,ih]

theorem pairing_symm {I : Type} (axes : List I) (G : I → I → Int)
    (hG : ∀ i j, G i j = G j i) (x y : Vec I) :
    pairing axes G x y = pairing axes G y x := by
  unfold pairing
  rw [sum_swap axes axes (fun i j => x i*G i j*y j)]
  have he : (fun j => sumTerms (fun i => x i*G i j*y j) axes) =
      (fun j => sumTerms (fun i => y j*G j i*x i) axes) := by
    funext j
    have h : (fun i => x i*G i j*y j) = (fun i => y j*G j i*x i) := by
      funext i
      rw [hG i j]
      ac_rfl
    rw [h]
  rw [he]

theorem pairing_add {I : Type} (axes : List I) (G : I → I → Int)
    (x y z : Vec I) :
    pairing axes G x (add y z) = pairing axes G x y + pairing axes G x z := by
  simp only [pairing,add,Int.mul_add,sum_add]

theorem pairing_scale {I : Type} (axes : List I) (G : I → I → Int)
    (x y : Vec I) (d : Int) :
    pairing axes G x (scale d y) = d*pairing axes G x y := by
  unfold pairing
  have he : (fun i => sumTerms (fun j => x i*G i j*scale d y j) axes) =
      (fun i => d*sumTerms (fun j => x i*G i j*y j) axes) := by
    funext i
    have h : (fun j => x i*G i j*scale d y j) =
        (fun j => d*(x i*G i j*y j)) := by
      funext j
      unfold scale
      ac_rfl
    rw [h,sum_smul]
  rw [he,sum_smul]

theorem pairing_sub {I : Type} (axes : List I) (G : I → I → Int)
    (x y z : Vec I) :
    pairing axes G x (sub y z) = pairing axes G x y - pairing axes G x z := by
  have h : sub y z = add y (scale (-1) z) := by
    funext i
    simp only [sub,add,scale,Int.neg_mul,Int.one_mul]
    omega
  rw [h,pairing_add,pairing_scale]
  omega

theorem pairing_combo {I : Type} (axes : List I) (G : I → I → Int)
    (x : Vec I) (support : List (Int × Vec I)) :
    pairing axes G x (combo support) =
      sumTerms (fun t => t.1 * pairing axes G x t.2) support := by
  induction support with
  | nil =>
    unfold pairing
    apply sumTerms_zero
    intro i _
    apply sumTerms_zero
    intro j _
    simp [combo,sumTerms]
  | cons t ts ih =>
    change pairing axes G x (add (scale t.1 t.2) (combo ts)) =
      t.1*pairing axes G x t.2 + sumTerms (fun t => t.1*pairing axes G x t.2) ts
    rw [pairing_add,pairing_scale,ih]

/-- A prefix is closed under integral linear combinations. The
ambient rational subspace is modeled after common denominator clearing. -/
structure Prefix (I : Type) where
  mem : Vec I → Prop
  zero_mem : mem zero
  add_mem : ∀ x y, mem x → mem y → mem (add x y)
  scale_mem : ∀ d x, mem x → mem (scale d x)

theorem Prefix.sub_mem {I : Type} (P : Prefix I) (x y : Vec I)
    (hx : P.mem x) (hy : P.mem y) : P.mem (sub x y) := by
  have h : sub x y = add x (scale (-1) y) := by
    funext i
    simp only [sub,add,scale,Int.neg_mul,Int.one_mul]
    omega
  rw [h]
  exact P.add_mem _ _ hx (P.scale_mem _ _ hy)

def Orthogonal {I : Type} (axes : List I) (G : I → I → Int)
    (P : Prefix I) (r : Vec I) : Prop :=
  ∀ v, P.mem v → pairing axes G r v = 0

/-- r is d times the orthogonal projection of x onto the complement:
the removed vector belongs to the prefix and r pairs to zero with it. -/
def Residual {I : Type} (axes : List I) (G : I → I → Int)
    (P : Prefix I) (d : Int) (x r : Vec I) : Prop :=
  P.mem (sub (scale d x) r) ∧ Orthogonal axes G P r

theorem residual_unique {I : Type} (axes : List I) (G : I → I → Int)
    (sym : ∀ i j, G i j = G j i)
    (definite : ∀ v, pairing axes G v v = 0 → v=zero)
    (P : Prefix I) (d : Int) (x r s : Vec I)
    (hr : Residual axes G P d x r) (hs : Residual axes G P d x s) : r=s := by
  have hm := P.sub_mem _ _ hs.1 hr.1
  have he : sub (sub (scale d x) s) (sub (scale d x) r) = sub r s := by
    funext i
    simp only [sub,scale]
    omega
  rw [he] at hm
  have h₁ := hr.2 _ hm
  have h₂ := hs.2 _ hm
  have hz : pairing axes G (sub r s) (sub r s)=0 := by
    -- Expand the first argument using symmetry, then linearity in the second.
    have h : pairing axes G (sub r s) (sub r s) =
        pairing axes G r (sub r s)-pairing axes G s (sub r s) := by
      calc
        pairing axes G (sub r s) (sub r s) =
            pairing axes G (sub r s) r-pairing axes G (sub r s) s :=
          pairing_sub axes G _ _ _
        _ = _ := by
          rw [pairing_symm axes G sym (sub r s) r,
            pairing_symm axes G sym (sub r s) s]
    omega
  have h := definite _ hz
  funext i
  have hi := congrArg (fun v : Vec I => v i) h
  change r i-s i=0 at hi
  omega

/-- Adding an arbitrary prefix lift changes no residual certificate. -/
theorem residual_shift {I : Type} (axes : List I) (G : I → I → Int)
    (P : Prefix I) (d : Int) (x r u : Vec I)
    (hu : P.mem u) (hr : Residual axes G P d x r) :
    Residual axes G P d (add x u) r := by
  refine ⟨?_,hr.2⟩
  have he : sub (scale d (add x u)) r = add (sub (scale d x) r) (scale d u) := by
    funext i
    simp only [sub,scale,add,Int.mul_add]
    omega
  rw [he]
  exact P.add_mem _ _ hr.1 (P.scale_mem _ _ hu)

/-- Residuals are linear in their column, with the same clearing factor. -/
theorem residual_add {I : Type} (axes : List I) (G : I → I → Int)
    (sym : ∀ i j, G i j=G j i) (P : Prefix I) (d : Int)
    (x y r s : Vec I) (hr : Residual axes G P d x r)
    (hs : Residual axes G P d y s) :
    Residual axes G P d (add x y) (add r s) := by
  constructor
  · have he : sub (scale d (add x y)) (add r s) =
        add (sub (scale d x) r) (sub (scale d y) s) := by
      funext i
      simp only [sub,scale,add,Int.mul_add]
      omega
    rw [he]
    exact P.add_mem _ _ hr.1 hs.1
  · intro v hv
    rw [pairing_symm axes G sym (add r s) v,pairing_add,
      pairing_symm axes G sym v r,pairing_symm axes G sym v s,
      hr.2 v hv,hs.2 v hv]
    omega

theorem residual_scale {I : Type} (axes : List I) (G : I → I → Int)
    (sym : ∀ i j, G i j=G j i) (P : Prefix I) (d k : Int)
    (x r : Vec I) (hr : Residual axes G P d x r) :
    Residual axes G P d (scale k x) (scale k r) := by
  constructor
  · have he : sub (scale d (scale k x)) (scale k r) =
        scale k (sub (scale d x) r) := by
      funext i
      simp only [sub,scale,Int.mul_sub]
      grind
    rw [he]
    exact P.scale_mem _ _ hr.1
  · intro v hv
    rw [pairing_symm axes G sym (scale k r) v,pairing_scale,
      pairing_symm axes G sym v r,hr.2 v hv,Int.mul_zero]

/-- The diagonal block determines the projected columns. Arbitrary
prefix shifts (the off-block HNF residues) disappear. -/
theorem lifted_column {I : Type} (axes : List I) (G : I → I → Int)
    (sym : ∀ i j, G i j=G j i)
    (definite : ∀ v, pairing axes G v v=0 → v=zero)
    (P : Prefix I) (d : Int) (x r u s : Vec I)
    (hr : Residual axes G P d x r) (hu : P.mem u)
    (hs : Residual axes G P d (add x u) s) : s=r :=
  residual_unique axes G sym definite P d (add x u) s r hs
    (residual_shift axes G P d x r u hu hr)

/-- Combine any number of columns before adding a prefix lift. -/
theorem residual_combo {I J : Type} (axes : List I) (G : I → I → Int)
    (sym : ∀ i j, G i j=G j i) (P : Prefix I) (d : Int)
    (cols : List J) (c : J → Int) (x r : J → Vec I)
    (h : ∀ j, j ∈ cols → Residual axes G P d (x j) (r j)) :
    Residual axes G P d (combo (cols.map (fun j => (c j,x j))))
      (combo (cols.map (fun j => (c j,r j)))) := by
  induction cols with
  | nil =>
    change Residual axes G P d zero zero
    constructor
    · have he : sub (scale d (zero : Vec I)) zero=zero := by
        funext i
        simp [sub,scale,zero]
      rw [he]
      exact P.zero_mem
    · intro v hv
      unfold pairing
      apply sumTerms_zero
      intro i _
      apply sumTerms_zero
      intro j _
      simp [zero]
  | cons j js ih =>
    have hj := h j (List.mem_cons.mpr (Or.inl rfl))
    have ht := ih (fun k hk => h k (List.mem_cons.mpr (Or.inr hk)))
    exact residual_add axes G sym P d _ _ _ _
      (residual_scale axes G sym P d (c j) _ _ hj) ht

/-- Entrywise congruence of the quotient Gram after an arbitrary
block lift. The two coefficient lists can describe different columns. -/
theorem block_metric_entry {I J : Type} (axes : List I) (G : I → I → Int)
    (sym : ∀ i j, G i j=G j i)
    (definite : ∀ v, pairing axes G v v=0 → v=zero)
    (P : Prefix I) (d : Int) (cols : List J)
    (x r : J → Vec I)
    (h : ∀ j, j ∈ cols → Residual axes G P d (x j) (r j))
    (c e : J → Int) (u v s t : Vec I) (hu : P.mem u) (hv : P.mem v)
    (hs : Residual axes G P d (add (combo (cols.map (fun j => (c j,x j)))) u) s)
    (ht : Residual axes G P d (add (combo (cols.map (fun j => (e j,x j)))) v) t) :
    pairing axes G s t =
      pairing axes G (combo (cols.map (fun j => (c j,r j))))
        (combo (cols.map (fun j => (e j,r j)))) := by
  have he := lifted_column axes G sym definite P d _ _ _ _ 
    (residual_combo axes G sym P d cols c x r h) hu hs
  have hf := lifted_column axes G sym definite P d _ _ _ _
    (residual_combo axes G sym P d cols e x r h) hv ht
  rw [he,hf]

/-- The clearing factor may change without changing the rational
projected column. This is the cross-multiplied uniqueness assertion. -/
theorem residual_rescale {I : Type} (axes : List I) (G : I → I → Int)
    (sym : ∀ i j, G i j=G j i) (P : Prefix I) (d k : Int)
    (x r : Vec I) (hr : Residual axes G P d x r) :
    Residual axes G P (k*d) x (scale k r) := by
  constructor
  · have he : sub (scale (k*d) x) (scale k r) =
        scale k (sub (scale d x) r) := by
      funext i
      simp only [sub,scale,Int.mul_sub,Int.mul_assoc]
    rw [he]
    exact P.scale_mem _ _ hr.1
  · intro v hv
    rw [pairing_symm axes G sym (scale k r) v,pairing_scale,
      pairing_symm axes G sym v r,hr.2 v hv,Int.mul_zero]

theorem residual_cross_scale {I : Type} (axes : List I) (G : I → I → Int)
    (sym : ∀ i j, G i j=G j i)
    (definite : ∀ v, pairing axes G v v=0 → v=zero)
    (P : Prefix I) (d e : Int) (x r s : Vec I)
    (hr : Residual axes G P d x r) (hs : Residual axes G P e x s) :
    scale e r = scale d s := by
  have h₁ := residual_rescale axes G sym P d e x r hr
  have h₂ := residual_rescale axes G sym P e d x s hs
  rw [Int.mul_comm d e] at h₂
  exact residual_unique axes G sym definite P (e*d) x _ _ h₁ h₂

/-- Expand the lifted projected pairing as an actual double sum:
this is the entrywise Hᵀ S H identity for the diagonal block. -/
theorem pairing_two_combos {I J : Type} (axes : List I) (G : I → I → Int)
    (sym : ∀ i j, G i j=G j i) (cols : List J)
    (c e : J → Int) (r : J → Vec I) :
    pairing axes G (combo (cols.map (fun j => (c j,r j))))
      (combo (cols.map (fun j => (e j,r j)))) =
      sumTerms (fun j => sumTerms (fun k =>
        c j * pairing axes G (r j) (r k) * e k) cols) cols := by
  rw [pairing_symm axes G sym (combo (cols.map (fun j => (c j,r j)))) _,
    pairing_combo]
  have hm : ∀ (f : J → Int) (l : List J),
      sumTerms (fun t : Int × Vec I => t.1 * pairing axes G
        (combo (cols.map (fun j => (e j,r j)))) t.2)
        (l.map (fun j => (f j,r j))) =
      sumTerms (fun j => f j * pairing axes G
        (combo (cols.map (fun k => (e k,r k)))) (r j)) l := by
    intro f l
    induction l with
    | nil => rfl
    | cons j js ih => simp only [List.map_cons,sumTerms,ih]
  rw [hm c cols]
  have heq : ∀ j, c j * pairing axes G (combo (cols.map (fun k => (e k,r k)))) (r j) =
      sumTerms (fun k => c j * pairing axes G (r j) (r k) * e k) cols := by
    intro j
    rw [pairing_symm axes G sym _ (r j),pairing_combo]
    have hn : ∀ l : List J,
        sumTerms (fun t : Int × Vec I => t.1 * pairing axes G (r j) t.2)
          (l.map (fun k => (e k,r k))) =
        sumTerms (fun k => e k * pairing axes G (r j) (r k)) l := by
      intro l
      induction l with
      | nil => rfl
      | cons k ks ih => simp only [List.map_cons,sumTerms,ih]
    rw [hn cols,← sum_smul]
    have h : (fun k => c j * (e k * pairing axes G (r j) (r k))) =
        (fun k => c j * pairing axes G (r j) (r k) * e k) := by
      funext k
      ac_rfl
    rw [h]
  have hfun := funext heq
  rw [hfun]

end BlockQuotientMetric
