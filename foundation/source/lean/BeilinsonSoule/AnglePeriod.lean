module

public import BeilinsonSoule.WordTests
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

/-!
A finite-difference lemma over an arbitrary abelian group. We use algebraic
duality on finitely supported vectors. No topology or growth assumption on
the functions is imposed.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Angle

open Finset
variable {T : Type*} [AddCommGroup T]

def diff (x : T) (f : T → ℚ) (t : T) := f (t + x) - f (t - x)

def grad (g : T → T → ℚ) (x y t : T) :=
  diff y (g x) t - diff x (g y) t

def Closed (J : T → T → T → ℚ) : Prop :=
  ∀ x y u t, diff u (J x y) t = diff y (J x u) t - diff x (J y u) t

def period (J : T → T → T → ℚ) : AddSubgroup T where
  carrier := {a | ∀ x y t, J x y (t + a) = J x y t}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x y t
    rw [← add_assoc, hb, ha]
  neg_mem' := by
    intro a ha x y t
    have e := ha x y (t + -a)
    rw [add_assoc, neg_add_cancel, add_zero] at e
    exact e.symm

theorem commute (x y : T) (f : T → ℚ) (t : T) :
    diff x (diff y f) t = diff y (diff x f) t := by
  unfold diff
  simp only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  abel

theorem adjust {J : T → T → T → ℚ} (h : Closed J) (g : T → T → ℚ) :
    Closed (J - grad g) := by
  have ds (x : T) (f a : T → ℚ) (t : T) :
      diff x (f - a) t = diff x f t - diff x a t := by
    simp only [diff,Pi.sub_apply]
    abel
  intro x y u t
  change diff u (J x y - (diff y (g x) - diff x (g y))) t =
    diff y (J x u - (diff u (g x) - diff x (g u))) t -
      diff x (J y u - (diff u (g y) - diff y (g u))) t
  simp only [ds, h x y u t, commute u y (g x), commute u x (g y), commute y x (g u)]
  abel

theorem wholeOrbit {a : T} (ha : ∀ n : ℕ, n ≠ 0 → n • a ≠ 0) (f : T → ℚ) :
    ∃ g : T → ℚ, ∀ t, g (t + a) - g t = f t := by
  classical
  let L : (T →₀ ℚ) →ₗ[ℚ] (T →₀ ℚ) :=
    (Finsupp.domLCongr (Equiv.addRight a)).toLinearMap - LinearMap.id
  have free : Function.Injective (fun n : ℕ => n • a) := by
    have step {i j : ℕ} (h : i < j) (e : i • a = j • a) : False := by
      apply ha (j - i) (by omega)
      exact add_left_cancel (a := i • a) (by rw [← add_nsmul, Nat.add_sub_of_le h.le, add_zero, e])
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => step h e.symm) (le_of_not_gt fun h => step h e)
  have hk : L.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    change (Finsupp.domLCongr (Equiv.addRight a)) c - c = 0 at hc
    have inv (t : T) : c (t+a) = c t := by
      have e := DFunLike.congr_fun (sub_eq_zero.mp hc) (t+a)
      simpa [Finsupp.domLCongr_apply,Finsupp.domCongr_apply] using e.symm
    ext t
    by_contra ht
    have stay (n : ℕ) : t + n • a ∈ c.support := by
      have e : c (t + n • a) = c t := by
        induction n with
        | zero => simp
        | succ n ih => rw [succ_nsmul, ← add_assoc, inv, ih]
      rw [Finsupp.mem_support_iff,e]
      exact ht
    let m : ℕ → ↥c.support := fun n => ⟨_,stay n⟩
    have hinj : Function.Injective m := fun i j e =>
      free (add_left_cancel (a := t) (congrArg Subtype.val e))
    let : Finite ℕ := Finite.of_injective m hinj
    exact not_finite ℕ
  obtain ⟨R,hr⟩ := L.exists_leftInverse_of_injective hk
  let F := Finsupp.linearCombination ℚ f
  refine ⟨fun t => F (R (Finsupp.single t 1)), fun t => ?_⟩
  have e : R (Finsupp.single (t+a) 1 - Finsupp.single t 1) = Finsupp.single t 1 := by
    have w := DFunLike.congr_fun hr (Finsupp.single t 1)
    simpa [L,Finsupp.domLCongr_single] using w
  rw [← map_sub, ← map_sub,e]
  simp [F]


theorem longStep {J : T → T → T → ℚ} (h : Closed J) (u : T)
    (hu : ∀ n : ℕ, n ≠ 0 → n • (u+u) ∉ period J) :
    ∃ g : T → T → ℚ, period J ≤ period (J - grad g) ∧ u+u ∈ period (J - grad g) := by
  let p := QuotientAddGroup.mk' (period J)
  have he (r s : T) (e : p r = p s) (x y : T) : J x y r = J x y s := by
    have ep : -r + s ∈ period J := QuotientAddGroup.eq.mp e
    have eq := ep x y r
    rwa [← add_assoc,add_neg_cancel,zero_add,eq_comm] at eq
  have ha (n : ℕ) (hn : n ≠ 0) : n • p (u+u) ≠ 0 := by
    rw [← map_nsmul]
    exact fun e => hu n hn ((QuotientAddGroup.eq_zero_iff _).mp e)
  let f (x : T) (v : T ⧸ period J) := J x u (v.out + u)
  have ef (x t : T) : f x (p t) = J x u (t+u) := by
    apply he
    rw [map_add, map_add]
    exact congrArg (· + p u) (Quotient.out_eq (p t))
  choose b hb using fun x => wholeOrbit ha (f x)
  let g (x t : T) := b x (p t)
  have dg (x : T) : diff u (g x) = J x u := by
    funext t
    change b x (p (t+u)) - b x (p (t-u)) = J x u t
    rw [show t+u = t-u+(u+u) by abel, map_add,hb,ef,sub_add_cancel]
  refine ⟨g, ?_, ?_⟩
  · intro a ea x y t
    have ep : p a = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ea
    have eg (i r : T) : g i (r + a) = g i r := by simp [g,map_add,ep]
    simp only [Pi.sub_apply,grad,diff,ea x y t,
      show t+a+y = t+y+a by abel, show t+a-y = t-y+a by abel,
      show t+a+x = t+x+a by abel, show t+a-x = t-x+a by abel,eg]
  · intro x y t
    have e := h x y u (t+u)
    rw [← dg x,← dg y,commute y u,commute x u] at e
    simp only [diff,add_sub_cancel_right, add_assoc t u u] at e
    simp only [Pi.sub_apply,grad,diff]
    linarith


theorem shortStep {J : T → T → T → ℚ} (h : Closed J) (u : T)
    (n : ℕ) (hn : n ≠ 0) (hnp : n • (u+u) ∈ period J) :
    ∃ g : T → T → ℚ, period J ≤ period (J - grad g) ∧ u+u ∈ period (J - grad g) := by
  let k (i : ℕ) (x t : T) := -∑ j ∈ range i, J x u (t + j • (u+u) + u)
  have hk (i : ℕ) (x y t : T) :
      grad (k i) x y t = J x y t - J x y (t + i • (u+u)) := by
    induction i with
    | zero => simp [k,grad,diff]
    | succ i ih =>
      have e := h x y u (t + i • (u+u) + u)
      simp only [diff,add_sub_cancel_right, add_assoc (t + i • (u+u)) u u] at e
      simp only [grad,diff,k,sum_range_succ,succ_nsmul,
        ← add_assoc t (i • (u+u)) (u+u)] at ih ⊢
      rw [show t+y+i • (u+u)+u = t+i • (u+u)+u+y by abel,
          show t-y+i • (u+u)+u = t+i • (u+u)+u-y by abel,
          show t+x+i • (u+u)+u = t+i • (u+u)+u+x by abel,
          show t-x+i • (u+u)+u = t+i • (u+u)+u-x by abel]
      linarith
  let g (x t : T) := (∑ i ∈ range n, k i x t) / (n:ℚ)
  have eh (x y t : T) : (J - grad g) x y t =
      (∑ i ∈ range n, J x y (t + i • (u+u))) / (n:ℚ) := by
    have e : grad g x y t = (∑ i ∈ range n, grad (k i) x y t) / (n:ℚ) := by
      simp only [grad,diff,g,sum_sub_distrib,sub_div]
    simp only [Pi.sub_apply,e,hk,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn
    rw [sub_div, mul_div_cancel_left₀ _ hn']
    abel
  refine ⟨g, ?_, ?_⟩
  · intro a ea x y t
    rw [eh,eh]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show t+a+i • (u+u) = t+i • (u+u)+a by abel,ea x y]
  · intro x y t
    rw [eh,eh]
    congr 1
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    have e := sum_range_sub (fun i => J x y (t + i • (u+u))) n
    simp only [succ_nsmul,zero_smul,add_zero,hnp x y t,sub_self] at e
    simpa only [add_assoc,add_comm,add_left_comm] using e

theorem adjoin {J : T → T → T → ℚ} (h : Closed J) (u : T) :
    ∃ g : T → T → ℚ, period J ≤ period (J - grad g) ∧ u+u ∈ period (J - grad g) := by
  by_cases hu : ∀ n : ℕ, n ≠ 0 → n • (u+u) ∉ period J
  · exact longStep h u hu
  push Not at hu
  obtain ⟨n,hn,hnp⟩ := hu
  exact shortStep h u n hn hnp

theorem finitePeriods {J : T → T → T → ℚ} (h : Closed J) (s : Finset T) :
    ∃ g : T → T → ℚ, ∀ u ∈ s, u+u ∈ period (J - grad g) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert u s _ ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨b,hb,hu⟩ := adjoin (adjust h g) u
    refine ⟨g+b, ?_⟩
    have e : J - grad (g+b) = J - grad g - grad b := by
      funext x y t
      simp only [Pi.add_apply,Pi.sub_apply,grad,diff]
      abel
    rw [e]
    intro t ht
    rcases mem_insert.mp ht with rfl | r
    · exact hu
    · exact hb (hg t r)

end BeilinsonSoule.Angle
