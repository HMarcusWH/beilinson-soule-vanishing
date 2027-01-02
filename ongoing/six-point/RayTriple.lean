import RayDiagonal
import RayAscent

/-!
Three distinct fixed lines force a determinant-one matrix to have at most two possibilities, without extracting roots.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Rays

open WeightProof.Frame WeightProof.OneCycle WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 2} {k d : ℕ}


variable {g : SGroup F 2}

theorem tor_scalar {A : Label F} (hg : g ∈ tor F) (hp : Point A)
    (h0 : A ≠ pole F 0) (h1 : A ≠ pole F 1) (hs : turn g.val A = A) :
    g.val.val = 1 ∨ g.val.val = -1 := by
  obtain ⟨v,hv,rfl⟩ := hp
  have v0 : v 0 ≠ 0 := fun h => h1 (pole_of_zero hv (by decide) h)
  have v1 : v 1 ≠ 0 := fun h => h0 (pole_of_zero hv (by decide) h)
  obtain ⟨hl,hr⟩ := (tor_iff _).mp hg
  rw [turn_line] at hs
  obtain ⟨c,hc⟩ := line_factor hs
  have e0 : c = g.val.val 0 0 := by
    have hh := congrFun hc 0
    simp [rowAct,vecMul,dotProduct,Fin.sum_univ_two,hl] at hh
    exact mul_right_cancel₀ v0 (hh.trans (mul_comm ..))
  have e1 : c = g.val.val 1 1 := by
    have hh := congrFun hc 1
    simp [rowAct,vecMul,dotProduct,Fin.sum_univ_two,hr] at hh
    exact mul_right_cancel₀ v1 (hh.trans (mul_comm ..))
  have hsq := upper_product (tor_upper _ hg)
  rw [← e0,← e1,← pow_two,sq_eq_one_iff] at hsq
  rcases hsq with h|h
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [one_apply,hl,hr,← e0,← e1,h]
  right
  ext i j
  fin_cases i <;> fin_cases j <;> simp [one_apply,hl,hr,← e0,← e1,h]

theorem finite_at_poles {A : Label F} {L : List (Label F)}
    (h : Admissible (pole F 1 :: pole F 0 :: A :: L)) :
    Finite (fixers (plane F) (pole F 1 :: pole F 0 :: A :: L)) := by
  let K := fixers (plane F) (pole F 1 :: pole F 0 :: A :: L)
  let S : Finset (Mat F 2) := {1,-1}
  have hw (g : K) : g.val.val.val ∈ S := by
    have hh : move (plane F) g.val (pole F 1 :: pole F 0 :: A :: L) =
        pole F 1 :: pole F 0 :: A :: L := g.property
    simp only [move,List.map_cons,List.cons.injEq] at hh
    have hg : g.val ∈ tor F := by
      change move (plane F) _ [pole F 1,pole F 0] = _
      simp only [move,List.map_cons,List.map_nil,hh.1,hh.2.1]
    have hn := List.nodup_cons.mp h.1
    have h0 : A ≠ pole F 0 := fun he =>
      (List.nodup_cons.mp hn.2).1 (List.mem_cons.mpr (.inl he.symm))
    have h1 : A ≠ pole F 1 := fun he =>
      hn.1 (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl he.symm)))
    simpa only [S,Finset.mem_insert,Finset.mem_singleton] using
      tor_scalar hg (h.2 A (by simp)) h0 h1 hh.2.2.1
  let f : K → S := fun g => ⟨_,hw g⟩
  exact Finite.of_injective f fun _ _ he =>
    Subtype.ext (Subtype.ext (Units.ext (congrArg Subtype.val he)))

theorem finite_moved {G V : Type} [Group G] {B : Design G V} {L : List V} (u : G)
    (hs : Finite (fixers B (move B u L))) : Finite (fixers B L) := by
  have hh (g : fixers B L) : u⁻¹*g.val*u ∈ fixers B (move B u L) := by
    change move B _ (move B u L) = _
    rw [move_mul,move_mul,← move_mul B u u⁻¹,mul_inv_cancel,move_one,
      show move B g.val L = L from g.property]
  let f : fixers B L → fixers B (move B u L) := fun g => ⟨_,hh g⟩
  refine Finite.of_injective f fun g h he => Subtype.ext ?_
  exact mul_left_cancel (mul_right_cancel (show u⁻¹*g.val*u = u⁻¹*h.val*u from
    congrArg Subtype.val he))

theorem plane_short (F : Type) [Field F] : ShortFixers (plane F) := by
  intro p hp L hL
  have he := hL.2
  match L with
  | [] | [_] | [_,_] => simp at he;omega
  | A::C::D::L =>
    have h : Admissible (A::C::D::L) := hL.1
    have hn : A ≠ C := fun he => (List.nodup_cons.mp h.1).1 (List.mem_cons.mpr (.inl he))
    obtain ⟨u,hu,hv⟩ := sl_pair (h.2 A (by simp)) (h.2 C (by simp)) hn
    have ha : (plane F).act u⁻¹ A = pole F 1 := by
      rw [← hu]
      exact (turn_mul u.val u.val⁻¹ _).symm.trans (by rw [mul_inv_cancel,turn_unit])
    have hc : (plane F).act u⁻¹ C = pole F 0 := by
      rw [← hv]
      exact (turn_mul u.val u.val⁻¹ _).symm.trans (by rw [mul_inv_cancel,turn_unit])
    apply finite_moved u⁻¹
    have hh := move_full (plane F) hL u⁻¹
    simp only [move,List.map_cons,ha,hc] at hh ⊢
    exact finite_at_poles hh.1

#print axioms tor_scalar
#print axioms finite_at_poles
#print axioms finite_moved
#print axioms plane_short

end WeightProof.Rays
