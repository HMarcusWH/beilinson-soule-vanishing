module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
For ascending constructible tests on a Noetherian space, a bounded
test on a dense sample of each irreducible closed family is equivalent
to one uniform bound. The dense samples and bounds can vary freely
with the closed family. Only sets and descending chain termination
are needed here.
-/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.Cost

variable {X : Type} (C : Set X → Prop)

structure ClosedRules : Prop where
  empty : C ∅
  all : C Set.univ
  meet : ∀ {A B}, C A → C B → C (A ∩ B)
  join : ∀ {A B}, C A → C B → C (A ∪ B)
  desc : WellFounded (fun A B : {S // C S} => A.val ⊂ B.val)

inductive Pieces : Set X → Prop where
  | diff {A B} : C A → C B → Pieces (A \ B)
  | join {A B} : Pieces A → Pieces B → Pieces (A ∪ B)

def Irred (Z : Set X) : Prop :=
  Z.Nonempty ∧ ∀ {A B : Set X}, C A → C B → Z ⊆ A ∪ B → Z ⊆ A ∨ Z ⊆ B

def DenseOn (Z S : Set X) : Prop :=
  ∀ W, C W → Z ∩ S ⊆ W → Z ⊆ W

variable {C}

theorem dichotomy (hC : ClosedRules C) {Z : Set X} (hZ : Irred C Z)
    {S : Set X} (h : Pieces C S) :
    (∃ W, C W ∧ ¬ Z ⊆ W ∧ Z ∩ S ⊆ W) ∨ (∃ W, C W ∧ ¬ Z ⊆ W ∧ Z \ W ⊆ S) := by
  induction h with
  | @diff A B a b =>
    by_cases ha : Z ⊆ A
    · by_cases hb : Z ⊆ B
      · obtain ⟨x,hx⟩ := hZ.1
        exact .inl ⟨∅,hC.empty,fun f => f hx,fun _ e => False.elim (e.2.2 (hb e.1))⟩
      exact .inr ⟨B,b,hb,fun _ e => ⟨ha e.1,e.2⟩⟩
    exact .inl ⟨A,a,ha,fun _ e => e.2.1⟩
  | @join A B _ _ ia ib =>
    rcases ia with ⟨U,u,hu,ha⟩ | ⟨U,u,hu,ha⟩
    · rcases ib with ⟨V,v,hv,hb⟩ | ⟨V,v,hv,hb⟩
      · refine .inl ⟨U ∪ V,hC.join u v,fun h => (hZ.2 u v h).elim hu hv,?_⟩
        rintro x ⟨xZ,xa|xb⟩
        · exact .inl (ha ⟨xZ,xa⟩)
        · exact .inr (hb ⟨xZ,xb⟩)
      exact .inr ⟨V,v,hv,fun _ e => .inr (hb e)⟩
    exact .inr ⟨U,u,hu,fun _ e => .inl (ha e)⟩

theorem single_bound (hC : ClosedRules C) (T : ℕ → Set X)
    (inc : Monotone T) (piece : ∀ n, Pieces C (T n))
    (sample : ∀ Z, C Z → Irred C Z → ∃ n, DenseOn C Z (T n)) :
    ∃ n, ∀ x, x ∈ T n := by
  have work (S : {Z // C Z}) : ∃ n, S.val ⊆ T n := by
    induction S using hC.desc.induction with
    | h S ih =>
      let Z := S.val
      have sub (A : Set X) (hA : C A) (ha : ¬ Z ⊆ A) : ∃ n, Z ∩ A ⊆ T n :=
        ih ⟨Z ∩ A,hC.meet S.prop hA⟩ ⟨Set.inter_subset_left,fun h => ha (fun _ hx => (h hx).2)⟩
      by_cases good : Irred C Z
      · obtain ⟨n,dense⟩ := sample Z S.prop good
        rcases dichotomy hC good (piece n) with ⟨W,w,hw,a⟩ | ⟨W,w,hw,a⟩
        · exact (hw (dense W w a)).elim
        obtain ⟨m,hm⟩ := sub W w hw
        refine ⟨max m n, fun x hx => ?_⟩
        by_cases h : x ∈ W
        · exact inc (le_max_left m n) (hm ⟨hx,h⟩)
        exact inc (le_max_right m n) (a ⟨hx,h⟩)
      by_cases ne : Z.Nonempty
      · have cover : ∃ A B, C A ∧ C B ∧ Z ⊆ A ∪ B ∧ ¬ Z ⊆ A ∧ ¬ Z ⊆ B := by
          by_contra no
          apply good
          refine ⟨ne,fun {A B} a b t => ?_⟩
          by_cases h : Z ⊆ A
          · exact .inl h
          by_cases k : Z ⊆ B
          · exact .inr k
          exact (no ⟨A,B,a,b,t,h,k⟩).elim
        obtain ⟨A,B,a,b,t,h,k⟩ := cover
        obtain ⟨m,hm⟩ := sub A a h
        obtain ⟨n,hn⟩ := sub B b k
        exact ⟨max m n, fun x hx => (t hx).elim
          (fun y => inc (le_max_left m n) (hm ⟨hx,y⟩))
          (fun y => inc (le_max_right m n) (hn ⟨hx,y⟩))⟩
      exact ⟨0,fun x hx => (ne ⟨x,hx⟩).elim⟩
  obtain ⟨n,hn⟩ := work ⟨Set.univ,hC.all⟩
  exact ⟨n,fun x => hn (Set.mem_univ x)⟩

theorem uniform_iff (hC : ClosedRules C) (T : ℕ → Set X)
    (inc : Monotone T) (piece : ∀ n, Pieces C (T n)) :
    (∃ n, ∀ x, x ∈ T n) ↔
      ∀ Z, C Z → Irred C Z → ∃ n, DenseOn C Z (T n) := by
  refine ⟨?_,single_bound hC T inc piece⟩
  rintro ⟨n,h⟩ Z _ _
  exact ⟨n,fun _ _ incl x hx => incl ⟨hx,h x⟩⟩

end BeilinsonSoule.Cost
