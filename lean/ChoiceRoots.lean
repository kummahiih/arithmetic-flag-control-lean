import CategoryEquation
import AgreementLiftCount

/-! A path on n vertices has n+1 prefix choices, including the empty one.
Disjoint paths encode independent choices. For an enumerated family at a
fixed index we also give a one-path bijection to the actual subgroups. -/
namespace ChoiceRoots
open CategoryEquation LatticeFiltration.FiltrationWords
open ChartSubgroups AgreementLiftCount GeneralHermite

def graph {V : Type} (R : V → V → Prop) : State V :=
  ⟨fun _ => False, fun _ => False, R⟩

theorem isClosed {V : Type} (R : V → V → Prop) : Closed (graph R) :=
  ⟨fun _ h => h, fun _ h => h⟩

def step (n : Nat) (i j : Fin n) : Prop := i.val + 1 = j.val
def pathPrefix {n : Nat} (d : Fin (n+1)) (i : Fin n) := i.val < d.val

theorem prefix_unique {n : Nat} (d e : Fin (n+1)) (h : pathPrefix d = pathPrefix e) :
    d = e := by
  apply Fin.ext
  by_cases lt : d.val < e.val
  · have eq := congrFun h (⟨d.val, by omega⟩ : Fin n)
    exact False.elim (Nat.lt_irrefl _ (Eq.mpr eq lt))
  by_cases gt : e.val < d.val
  · have eq := congrFun h (⟨e.val, by omega⟩ : Fin n)
    exact False.elim (Nat.lt_irrefl _ (Eq.mp eq gt))
  omega

theorem path {n : Nat} (S : Fin n → Prop) :
    Root (step n) S ↔ ∃ d : Fin (n+1), S = pathPrefix d := by
  constructor
  · intro h
    cases n with
    | zero => exact ⟨0,funext fun i => Fin.elim0 i⟩
    | succ m =>
      let w : Nat → Fin (m+1) := fun i => if a : i < m+1 then ⟨i,a⟩ else 0
      have adj : Root (Adjacent w (m+1)) S := by
        rintro _ _ ⟨i,hi,rfl,rfl⟩
        apply h
        simp [step,w,hi,show i < m+1 by omega]
      obtain ⟨k,hk,hS⟩ := (word_cut w S _).mp adj
      refine ⟨⟨k,by omega⟩,funext fun i => propext ?_⟩
      simpa only [w,dite_eq_left i.isLt,Fin.eta,pathPrefix] using hS i.val i.isLt
  · rintro ⟨d,rfl⟩ i j e hv
    unfold step at e
    unfold pathPrefix at *
    omega

variable {A : Type}
abbrev Label (n : A → Nat) := (a : A) × Fin (n a)
def link (n : A → Nat) (u v : Label n) : Prop :=
  ∃ (a : A) (i j : Fin (n a)), u = ⟨a,i⟩ ∧ v = ⟨a,j⟩ ∧ step (n a) i j

/-- Each selection solving the single equation is described by a unique
vector of digits. In particular a radix-one factor needs no vertex. -/
theorem digits (n : A → Nat) (S : Label n → Prop) :
    P S - (P S - graph (link n)) = Z ↔
      ∃ d : (a : A) → Fin (n a + 1),
        (∀ a i, S ⟨a,i⟩ ↔ i.val < (d a).val) ∧
        ∀ e : (a : A) → Fin (n a + 1), (∀ a i, S ⟨a,i⟩ ↔ i.val < (e a).val) → e = d := by
  rw [equation_iff_root (isClosed _) S]
  constructor
  · intro h
    have parts (a : A) : ∃ d : Fin (n a + 1), (fun i => S ⟨a,i⟩) = pathPrefix d := by
      apply (path _).mp
      exact fun i j he => h _ _ ⟨a,i,j,rfl,rfl,he⟩
    let d := fun a => Classical.choose (parts a)
    have spec (a : A) : (fun i => S ⟨a,i⟩) = pathPrefix (d a) := Classical.choose_spec (parts a)
    refine ⟨d,fun a i => Iff.of_eq (congrFun (spec a) i),?_⟩
    intro e he
    exact funext fun a => prefix_unique _ _ ((funext fun i => propext (he a i)).symm.trans (spec a))
  · rintro ⟨d,h,_⟩ _ _ ⟨a,i,j,rfl,rfl,hij⟩ hv
    exact (h a i).mpr (Nat.lt_trans (show i.val < j.val from Nat.lt_of_succ_le (Nat.le_of_eq hij)) ((h a j).mp hv))

/-- The j-th subgroup is represented by selecting the first j vertices.
The zero-count case uses the inconsistent constant equation in the text. -/
theorem subgroup_code {k : Nat} {test : Chart k → Prop} (X : Family test)
    (m n : Nat) (h : X.count m = n+1) :
    ∃ read : Fin (n+1) → Subgroup k,
      (∀ L, HasIndex L m ∧ Realizes test L ↔ ∃ d, read d = L) ∧
      (∀ d e, read d = read e → d = e) ∧
      (∀ S : Fin n → Prop, P S - (P S - graph (step n)) = Z ↔
        ∃ d : Fin (n+1), S = pathPrefix d) := by
  obtain ⟨nd,len,mem⟩ := X.subgroups_spec m
  have size := len.trans h
  let ix := fun d : Fin (n+1) => (⟨d.val,by rw [size]; exact d.isLt⟩ : Fin (X.subgroups m).length)
  refine ⟨fun d => (X.subgroups m).get (ix d),?_,?_,?_⟩
  · intro L
    rw [← mem L,List.mem_iff_get]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨⟨j.val,by rw [← size]; exact j.isLt⟩,hj⟩
    · rintro ⟨d,hd⟩
      exact ⟨ix d,hd⟩
  · intro d e hd
    exact Fin.ext ((nd.getElem_inj (hi := (ix d).isLt) (hj := (ix e).isLt)).mp hd)
  · intro S
    exact (equation_iff_root (isClosed _) S).trans (path S)

end ChoiceRoots
