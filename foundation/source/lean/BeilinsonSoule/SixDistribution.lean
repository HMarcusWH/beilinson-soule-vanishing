module

public import BeilinsonSoule.AnglePeriod
public import BeilinsonSoule.SixPencil

/-!
Normalize the diameter terms. The transfer is defined on a free
vector space of finite sums. Growth at one coefficient of maximal
absolute value gives injectivity. This imposes no boundedness on
the functions in the dual.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Six

open Finset

variable {G : Type*} [AddCommGroup G]

structure Halves (G : Type*) [AddCommGroup G] where
  o : G
  ne : o ≠ 0
  order : o+o = 0
  root : G → G
  twice : ∀ t, root t+root t=t
  both : ∀ x t, x+x=t → x=root t ∨ x=root t+o

namespace Halves

variable (p : Halves G)

def delta (t : G) : G →₀ ℚ := Finsupp.single t 1

def pull : (G →₀ ℚ) →ₗ[ℚ] (G →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun t => delta (p.root t)+delta (p.root t+p.o))

theorem pull_delta (t : G) : p.pull (delta t) = delta (p.root t)+delta (p.root t+p.o) := by
  simp [pull,delta]

theorem pull_eval (c : G →₀ ℚ) (x : G) : p.pull c x = c (x+x) := by
  classical
  have point (t : G) : p.pull (delta t) x = delta t (x+x) := by
    rw [pull_delta]
    have hn : p.root t ≠ p.root t+p.o := by simpa using p.ne
    by_cases h : x+x = t
    · rcases p.both x t h with a|a
      · simp [delta,a,hn.symm,p.twice]
      · simp [delta,a,hn, add_add_add_comm (p.root t) p.o, p.order,p.twice]
    · have a : p.root t ≠ x := fun e => h (e ▸ p.twice t)
      have b : p.root t+p.o ≠ x := by
        intro e
        apply h
        rw [← e,add_add_add_comm,p.order,p.twice,add_zero]
      simp [delta,a,b,Ne.symm h]
  let atx := Finsupp.lapply x (R:=ℚ) (M:=ℚ)
  let atd := Finsupp.lapply (x+x) (R:=ℚ) (M:=ℚ)
  have he : atx.comp p.pull = atd := by
    apply Finsupp.lhom_ext'
    intro t
    apply LinearMap.ext_ring
    exact point t
  exact DFunLike.congr_fun he c

def operator : (G →₀ ℚ) →ₗ[ℚ] (G →₀ ℚ) := LinearMap.id - (2 : ℚ) • p.pull

theorem trivial_kernel : p.operator.ker = ⊥ := by
  classical
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  by_contra hn
  obtain ⟨t,ht,hm⟩ := c.support.exists_max_image (fun x => |c x|)
    (Finsupp.support_nonempty_iff.mpr hn)
  have ht' := abs_pos.mpr (Finsupp.mem_support_iff.mp ht)
  let u := p.root t
  have e : c u = 2*c t := by
    have hu := DFunLike.congr_fun (sub_eq_zero.mp hc) u
    simpa [p.pull_eval,u,p.twice] using hu
  have hu : u ∈ c.support := by
    rw [Finsupp.mem_support_iff,e]
    exact mul_ne_zero (by norm_num) (Finsupp.mem_support_iff.mp ht)
  have a : |c u| ≤ |c t| := hm u hu
  rw [e] at a
  rcases le_total 0 (c t) with g | g
  · rw [abs_of_nonneg g] at a ht'
    linarith [le_abs_self (2*c t)]
  · rw [abs_of_nonpos g] at a ht'
    linarith [neg_le_abs (2*c t)]

def dist (g : G → ℚ) (t : G) := g t - 2*(g (p.root t)+g (p.root t+p.o))

theorem solve (f : G → ℚ) : ∃ g, p.dist g = f := by
  obtain ⟨R,hr⟩ := p.operator.exists_leftInverse_of_injective p.trivial_kernel
  let L := (Finsupp.linearCombination ℚ f).comp R
  refine ⟨fun x => L (delta x),funext fun t => ?_⟩
  have e : L (p.operator (delta t)) = f t := by
    have e' : R (p.operator (delta t)) = delta t := DFunLike.congr_fun hr (delta t)
    simp only [L,LinearMap.comp_apply,e']
    simp [delta]
  simpa [operator,p.pull_delta,dist,mul_add] using e

theorem evaluate (g : G → ℚ) (x : G) : p.dist g (x+x) = g (x+x)-2*(g x + g (x+p.o)) := by
  have eq : g x + g (x+p.o) = g (p.root (x+x)) + g (p.root (x+x)+p.o) := by
    rcases p.both x (x+x) rfl with e|e
    · nth_rw 1 2 [e]
    · nth_rw 1 2 [e]
      rw [add_assoc,p.order,add_zero,add_comm]
  rw [dist,eq]

theorem solve_odd (f : G → ℚ) (odd : ∀ t, f (-t) = -f t) :
    ∃ h : G → ℚ, (∀ t, h (-t) = -h t) ∧
      ∀ x, h (x+x) - 2*(h x + h (x+p.o)) = f (x+x) := by
  obtain ⟨g,hg⟩ := p.solve f
  refine ⟨fun x => (g x - g (-x))/2, fun t => by simp only [neg_neg]; ring,?_⟩
  intro x
  have a := (p.evaluate g x).symm.trans (congrFun hg _)
  have b := (p.evaluate g (-x)).symm.trans (congrFun hg _)
  have ho : -p.o = p.o := neg_eq_of_add_eq_zero_right p.order
  rw [← neg_add,odd] at b
  dsimp only
  rw [neg_add x p.o,ho]
  linarith

end Halves
end BeilinsonSoule.Six
