module

public import BeilinsonSoule.ScalarSpectra

/-!
A finite realization cannot be zero all along a forward orbit and
nonzero just before the orbit. A triangular Hankel minor certifies this
for any word with a right inverse under the evaluation.
-/

@[expose] public section

namespace BeilinsonSoule.Hankel

open Module WordTests Unshuffle Finset

universe u

variable {F : Type u} [Field F] {α : Type} {r : ℕ}

def repeatLeft (p : List α) : ℕ → List α
  | 0 => []
  | n+1 => repeatLeft p n ++ p

def repeatRight (q v : List α) : ℕ → List α
  | 0 => v
  | n+1 => q ++ repeatRight q v n

variable {f : List α → F} {p q : List α}

def Cancels (f : List α → F) (p q : List α) : Prop :=
  ∀ u v, f (u ++ p ++ q ++ v) = f (u ++ v)

omit [Field F] in
theorem reduces (e : Cancels f p q) (v : List α) (i j : ℕ) (h : j ≤ i) :
    f (repeatLeft p i ++ repeatRight q v j) = f (repeatLeft p (i-j) ++ v) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [repeatLeft, repeatRight, ← List.append_assoc, Nat.succ_sub_succ_eq_sub]
      rw [e]
      exact ih i (by omega)

theorem reaches (rep : Realizes f r) (inv : Cancels f p q)
    (v : List α) (non : f v ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ r ∧ f (repeatLeft p n ++ v) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨V,add,m,fd,bnd,D,x,l,wit⟩ := rep
  let c (j : Fin (r+1)) := run D x (repeatRight q v j.val)
  let a (i : Fin (r+1)) := l.comp (mat D (repeatLeft p i.val))
  have eq (i j : Fin (r+1)) (hij : j.val ≤ i.val) :
      a i (c j) = f (repeatLeft p (i.val-j.val) ++ v) := by
    rw [← reduces inv v _ _ hij, wit, runApp]
    exact congrArg l (matRun ..)
  have ind : LinearIndependent F c := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    by_contra ne
    let s := univ.filter (fun k => g k ≠ 0)
    obtain ⟨i,hi,maxi⟩ := s.exists_max_image Fin.val
      ⟨j,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
    have nz : g i ≠ 0 := (mem_filter.mp hi).2
    have only (k : Fin (r+1)) (_ : k ∈ univ) (kn : k ≠ i) : g k • a i (c k) = 0 := by
      by_cases nk : g k = 0
      · rw [nk, zero_smul]
      have le := maxi k (mem_filter.mpr ⟨mem_univ _,nk⟩)
      rw [eq i k le, h _ (by omega) (by omega), smul_zero]
    have z := congrArg (a i) hg
    rw [map_sum, map_zero] at z
    simp only [map_smul] at z
    rw [sum_eq_single i only (by simp), eq i i le_rfl, Nat.sub_self,
      repeatLeft, List.nil_append, smul_eq_mul] at z
    exact (mul_ne_zero nz non) z
  have large := ind.fintype_card_le_finrank.trans bnd
  rw [Fintype.card_fin] at large
  omega

theorem cancels_two (law : Law f) (X y : α) : Cancels f [X,y] [y,X] := by
  intro u v
  have a := law.drop (u ++ [X]) y ([X] ++ v)
  have b := law.drop u X v
  simp only [List.append_assoc, List.cons_append, List.nil_append] at a b ⊢
  exact a.trans b

theorem cone (law : Law f) (X y : α) (v : List α) (non : f v ≠ 0)
    (zero : ∀ n : ℕ, 0 < n → f (repeatLeft [X,y] n ++ v) = 0) :
    ¬ FiniteWord f := by
  rintro ⟨V,add,m,fd,D,x,l,h⟩
  have r : Realizes f (finrank F V) := ⟨V,add,m,fd,le_rfl,D,x,l,h⟩
  obtain ⟨k,hk,_,z⟩ := reaches r (cancels_two law X y) v non
  exact z (zero k hk)

end BeilinsonSoule.Hankel
