import CategoryEquation

/-! Each block consists of a first new label and the remaining new labels.
A nonsingleton block repeats its first label after its last. The equal ends
exclude internal cuts. Disjoint blocks allow all cuts between blocks. -/
namespace BlockEncoder

open CategoryEquation

variable {V : Type}

abbrev Block (V : Type) := V × List V
def labels (b : Block V) := b.1 :: b.2
def piece (b : Block V) := if b.2.isEmpty then labels b else labels b ++ [b.1]
def frame (bs : List (Block V)) := bs.flatMap labels
def encode (bs : List (Block V)) := bs.flatMap piece
def word (a : V) (xs : List V) (i : Nat) := xs[i]?.getD a

theorem mem_piece (b : Block V) (x : V) : x ∈ piece b ↔ x ∈ labels b := by
  unfold piece
  split
  · exact Iff.rfl
  · rw [List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.elim id (fun e => e.symm ▸ List.mem_cons_self), Or.inl⟩

theorem mem_encode (bs : List (Block V)) (x : V) : x ∈ encode bs ↔ x ∈ frame bs := by
  simp only [encode, frame, List.mem_flatMap, mem_piece]

/-- A list cut compares the two sets of letters, ignoring multiplicity. -/
def Cut (xs : List V) (k : Nat) : Prop :=
  k ≤ xs.length ∧ ∀ x, x ∈ xs.take k → x ∉ xs.drop k

theorem letters_take (a : V) (xs : List V) (k : Nat) (hk : k ≤ xs.length) (x : V) :
    Letters (word a xs) k x ↔ x ∈ xs.take k := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine List.mem_iff_getElem?.mpr ⟨i, ?_⟩
    rw [List.getElem?_take, ite_eq_left hi]
    simp only [word, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hk), Option.getD_some]
  · intro hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    rw [List.getElem?_take] at hi
    split at hi
    · exact ⟨i, by assumption, by simp [word, hi]⟩
    · contradiction

theorem legal_iff_cut (a : V) (xs : List V) (k : Nat) :
    LegalCut (word a xs) xs.length k ↔ Cut xs k := by
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, ?_⟩
    intro x lx rx
    obtain ⟨i, hi, ei⟩ := (letters_take a xs k hk x).mpr lx
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp rx
    rw [List.getElem?_drop] at hj
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hj
    exact h i (k+j) hi (by omega) lt (ei.trans (by simp [word, hj]))
  · rintro ⟨hk, h⟩
    refine ⟨hk, ?_⟩
    intro i j hi hj hjn e
    apply h (word a xs j) ((letters_take a xs k hk _).mp ⟨i, hi, e⟩)
    refine List.mem_iff_getElem?.mpr ⟨j-k, ?_⟩
    rw [List.getElem?_drop, Nat.add_sub_of_le hj]
    simp only [word, List.getElem?_eq_getElem hjn, Option.getD_some]

theorem cut_append (xs ys : List V)
    (fresh : ∀ x, x ∈ xs → x ∉ ys) (k : Nat) :
    Cut (xs ++ ys) (xs.length + k) ↔ Cut ys k := by
  unfold Cut
  rw [List.length_append, List.take_append, List.drop_append,
      List.take_of_length_le (Nat.le_add_right xs.length k),
      List.drop_eq_nil_of_le (Nat.le_add_right xs.length k),
      List.nil_append, Nat.add_sub_cancel_left]
  constructor
  · rintro ⟨h, legal⟩
    exact ⟨by omega, fun x hx => legal x (List.mem_append.mpr (Or.inr hx))⟩
  · rintro ⟨h, legal⟩
    refine ⟨by omega, ?_⟩
    intro x hx ex
    rcases List.mem_append.mp hx with hx | hx
    · exact fresh x hx (List.mem_of_mem_drop ex)
    · exact legal x hx ex

theorem no_internal_cut (b : Block V) (ys : List V) (k : Nat)
    (h : Cut (piece b ++ ys) k) (hk : 0 < k) : (piece b).length ≤ k := by
  obtain ⟨x, rest⟩ := b
  cases rest with
  | nil => simp [piece, labels]; omega
  | cons y zs =>
    let xs := x :: y :: zs
    change Cut ((xs ++ [x]) ++ ys) k at h
    change (xs ++ [x]).length ≤ k
    rw [List.length_append, List.length_singleton]
    apply Classical.byContradiction
    intro hn
    have le : k ≤ xs.length := by omega
    apply h.2 x
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      simp [xs]
    · rw [List.append_assoc, List.drop_append_of_le_length le]
      exact List.mem_append.mpr (Or.inr (by simp))

/-- Cuts occur exactly after whole blocks, including the empty prefix. -/
theorem cut_iff_boundary (bs : List (Block V)) (distinct : (frame bs).Nodup) (k : Nat) :
    Cut (encode bs) k ↔ ∃ r ≤ bs.length, k = (encode (bs.take r)).length := by
  induction bs generalizing k with
  | nil => simp [Cut, encode]
  | cons b bs ih =>
    change (labels b ++ frame bs).Nodup at distinct
    obtain ⟨_, nd, dis⟩ := List.nodup_append.mp distinct
    have fresh : ∀ x, x ∈ piece b → x ∉ encode bs := by
      intro x hx ex
      exact dis x ((mem_piece b x).mp hx) x ((mem_encode bs x).mp ex) rfl
    change Cut (piece b ++ encode bs) k ↔ _
    constructor
    · intro h
      by_cases hz : k = 0
      · exact ⟨0, Nat.zero_le _, by simp [hz, encode]⟩
      have le := no_internal_cut b (encode bs) k h (by omega)
      have h' := (cut_append _ _ fresh (k - (piece b).length)).mp
        (by rwa [Nat.add_sub_of_le le])
      obtain ⟨r, hr, he⟩ := (ih nd _).mp h'
      refine ⟨r+1, Nat.succ_le_succ hr, ?_⟩
      rw [List.take_succ_cons]
      change k = (piece b ++ encode (bs.take r)).length
      rw [List.length_append]
      omega
    · rintro ⟨r, hr, rfl⟩
      cases r with
      | zero => simp [Cut, encode]
      | succ r =>
        rw [List.take_succ_cons]
        change Cut _ (piece b ++ encode (bs.take r)).length
        rw [List.length_append, cut_append _ _ fresh]
        exact (ih nd _).mpr ⟨r, Nat.le_of_succ_le_succ hr, rfl⟩

theorem boundary_letters (a : V) (bs : List (Block V)) (r : Nat) :
    Letters (word a (encode bs)) (encode (bs.take r)).length =
      (fun x => x ∈ frame (bs.take r)) := by
  have split : encode bs = encode (bs.take r) ++ encode (bs.drop r) := by
    rw [encode, encode, encode, ← List.flatMap_append, List.take_append_drop]
  have hk : (encode (bs.take r)).length ≤ (encode bs).length :=
    by rw [split, List.length_append]; omega
  funext x
  apply propext
  rw [letters_take a _ _ hk x, split, List.take_append_of_le_length (Nat.le_refl _),
    List.take_length, mem_encode]

/-- Every label is placed in exactly one nonempty increment. The solutions
are precisely the cumulative stages. The fallback a is unused on the word. -/
theorem equation_iff_stage (a : V) (bs : List (Block V))
    (distinct : (frame bs).Nodup) (cover : ∀ x, x ∈ frame bs) (S : V → Prop) :
    P S - (P S - H (word a (encode bs)) (encode bs).length) = Z ↔
      ∃ r ≤ bs.length, S = (fun x => x ∈ frame (bs.take r)) := by
  have covers : Covers (word a (encode bs)) (encode bs).length := by
    intro x
    rw [letters_take a _ _ (Nat.le_refl _) x, List.take_length, mem_encode]
    exact cover x
  rw [roots_iff_legal_cuts _ _ covers]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (cut_iff_boundary bs distinct k).mp
      ((legal_iff_cut a _ _).mp hk)
    exact ⟨r, hr, boundary_letters a bs r⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, (legal_iff_cut a _ _).mpr ((cut_iff_boundary bs distinct _).mpr ⟨r, hr, rfl⟩),
      (boundary_letters a bs r).symm⟩

/-- One extra singleton factor for each block of at least two labels. -/
theorem encode_length (bs : List (Block V)) :
    (encode bs).length = (frame bs).length + (bs.filter (fun b => !b.2.isEmpty)).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (piece b ++ encode bs).length =
      (labels b ++ frame bs).length + _
    rw [List.length_append, List.length_append, ih, List.filter_cons]
    cases he : b.2.isEmpty <;> simp [piece, he] <;> omega

end BlockEncoder
