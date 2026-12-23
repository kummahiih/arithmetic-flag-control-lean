import BlockHermiteCounting

/-! A finite interval for a strict slope test followed by an arbitrary local
test. All powers are integral. The local test need not be monotone. -/

namespace ScaledThreshold

open GeneralHermite

def scaleVec (d : Nat) : (n : Nat) → Vec n → Vec n
  | 0, _ => ()
  | n+1, x => (scaleVec d n x.1, (d : Int) * x.2)

def dilate (d : Nat) : {n : Nat} → Chart n → Chart n
  | _, .empty => .empty
  | _, .step H x a => .step (dilate d H) (scaleVec d _ x) ((d : Int) * a)

theorem scale_bounded {n d : Nat} (hd : 0 < d) (H : Chart n) (x : Vec n)
    (hx : bounded H x) : bounded (dilate d H) (scaleVec d n x) := by
  induction H with
  | empty => trivial
  | @step n H b a ih =>
    change bounded H x.1 ∧ 0 ≤ x.2 ∧ x.2 < a at hx
    have h := Int.natCast_pos.mpr hd
    exact ⟨ih x.1 hx.1, Int.mul_nonneg (Int.le_of_lt h) hx.2.1,
      Int.mul_lt_mul_of_pos_left hx.2.2 h⟩

theorem scale_chart {n d : Nat} (hd : 0 < d) (H : Chart n) (hn : Normal H) :
    Normal (dilate d H) ∧ pivotProduct (dilate d H) = pivotProduct H * d^n := by
  induction H with
  | empty => simp [dilate, Normal, pivotProduct]
  | @step n H b a ih =>
    change Normal H ∧ bounded H b ∧ 0 < a at hn
    obtain ⟨h, e⟩ := ih hn.1
    have hi := Int.natCast_pos.mpr hd
    refine ⟨⟨h, scale_bounded hd H b hn.2.1, Int.mul_pos hi hn.2.2⟩, ?_⟩
    change ((d : Int)*a).toNat * pivotProduct (dilate d H) =
      a.toNat * pivotProduct H * d^(n+1)
    rw [Int.toNat_mul (Int.le_of_lt hi) (Int.le_of_lt hn.2.2),
      Int.toNat_natCast, e, Nat.pow_succ]
    ac_rfl

/-- Try the interval [lo, lo+fuel], using its endpoint as the fallback.
The theorem below requires the endpoint to pass. -/
def scan (test : Nat → Bool) (lo : Nat) : Nat → Nat
  | 0 => lo
  | f+1 => if test lo then lo else scan test (lo+1) f

theorem scan_spec (test : Nat → Bool) (lo f : Nat) (h : test (lo+f) = true) :
    lo ≤ scan test lo f ∧ test (scan test lo f) = true ∧
    ∀ q, lo ≤ q → test q = true → scan test lo f ≤ q := by
  induction f generalizing lo with
  | zero => exact ⟨Nat.le_refl _, h, fun _ hq _ => hq⟩
  | succ f ih =>
    rw [scan]
    split
    · exact ⟨Nat.le_refl _, by assumption, fun _ hq _ => hq⟩
    · rename_i ht
      rw [show lo + (f+1) = lo+1+f by omega] at h
      obtain ⟨hl, hp, hm⟩ := ih (lo+1) h
      refine ⟨by omega, hp, ?_⟩
      intro q hq hpass
      have : lo ≠ q := by intro e; exact ht (e.symm ▸ hpass)
      exact hm q (by omega) hpass

theorem between (test : Nat → Bool) (lo hi : Nat) (hl : lo ≤ hi)
    (h : test hi = true) :
    let a := scan test lo (hi-lo)
    lo ≤ a ∧ a ≤ hi ∧ test a = true ∧
      ∀ q, lo ≤ q → test q = true → a ≤ q := by
  obtain ⟨h₁,h₂,h₃⟩ := scan_spec test lo (hi-lo) (by rwa [Nat.add_sub_of_le hl])
  exact ⟨h₁, h₃ hi hl h, h₂, h₃⟩

/-- T is the powered previous determinant, D the current determinant and
r the previous rank. Use r = 1, T = 0 for the initial step. -/
def volume (T D r q : Nat) : Bool := decide (T < (q*q*D)^r)

def threshold (T D r : Nat) := scan (volume T D r) 1 T

theorem threshold_spec {T D r : Nat} (hD : 0 < D) (hr : 0 < r) :
    0 < threshold T D r ∧
      ∀ q, threshold T D r ≤ q ↔ 0 < q ∧ volume T D r q = true := by
  have he : volume T D r (1+T) = true := by
    have hp : 0 < 1+T := by omega
    apply decide_eq_true
    exact Nat.lt_of_lt_of_le (show T < 1+T by omega)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ hp)
        (Nat.le_trans (Nat.le_mul_of_pos_right _ hD)
          (Nat.le_self_pow (Nat.ne_of_gt hr) _)))
  obtain ⟨hl, ht, hm⟩ := scan_spec (volume T D r) 1 T he
  refine ⟨hl, fun q => ⟨fun h => ⟨Nat.le_trans hl h, ?_⟩, fun h => hm q h.1 h.2⟩⟩
  have hlt : T < (threshold T D r * threshold T D r * D)^r := of_decide_eq_true ht
  exact decide_eq_true (Nat.lt_of_lt_of_le hlt
    (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul h h) (Nat.le_refl D)) r))

/-- The first positive scale whose index reaches the threshold. -/
def multiplier (h w s : Nat) : Nat :=
  scan (fun d => decide (h ≤ w*d^s)) 1 (h-1)

theorem multiplier_spec {h w s : Nat} (hh : 0 < h) (hw : 0 < w) (hs : 0 < s) :
    let a := multiplier h w s
    0 < a ∧ a ≤ h ∧ h ≤ w*a^s ∧ ∀ d, 0 < d → h ≤ w*d^s → a ≤ d := by
  have he : h ≤ w*h^s :=
    Nat.le_trans (Nat.le_self_pow (Nat.ne_of_gt hs) _) (Nat.le_mul_of_pos_left _ hw)
  obtain ⟨hl, hu, ht, hm⟩ := between (fun d => decide (h ≤ w*d^s)) 1 h hh
    (decide_eq_true he)
  exact ⟨hl, hu, of_decide_eq_true ht, fun d hd hq => hm d hd (decide_eq_true hq)⟩

def endpoint (h w s : Nat) := w * multiplier h w s ^ s

def chooseIndex (test : Nat → Bool) (h w s : Nat) : Nat :=
  scan test h (endpoint h w s - h)

/-- Local optimality above a prescribed threshold h. The only geometric
input is acceptance of the positive dilates of one witness. -/
theorem scaled_search {test : Nat → Bool} {h w s : Nat}
    (hh : 0 < h) (hw : 0 < w) (hs : 0 < s)
    (scaled : ∀ d, 0 < d → test (w*d^s) = true) :
    let g := chooseIndex test h w s
    h ≤ g ∧ g ≤ endpoint h w s ∧ test g = true ∧
      ∀ q, h ≤ q → test q = true → g ≤ q := by
  obtain ⟨hp, _, hl, _⟩ := multiplier_spec hh hw hs
  exact between test h (endpoint h w s) hl (scaled _ hp)

-- The volume test is strict. A threshold of 3 can skip an inadmissible
-- index 3 even when index 2 is allowed. The endpoint can itself win.
example : threshold 16 4 1 = 3 := by decide
example : endpoint 3 4 2 = 4 := by decide
example : chooseIndex (fun q => decide (q = 2 ∨ q = 4)) 3 4 2 = 4 := by decide
example : endpoint 5 4 2 = 16 := by decide

end ScaledThreshold
