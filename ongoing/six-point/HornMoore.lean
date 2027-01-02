import HornCorrection

/-!
Normalization of both representatives and witnesses in the signed-basis complex.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Horn

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


open WeightProof.ConfigK

theorem improve_class (i : Fin (d+1)) {x : Chains F (d+1)}
    (h : Ready i.val x) (hc : down F d x = 0) :
    (output F (d+1)).mkQ (improve i x) = (output F (d+1)).mkQ x := by
  rw [improve,map_sub]
  have he := correction i.castSucc i (Or.inl rfl) h
  rw [hc,map_zero,add_zero] at he
  have hh : (output F (d+1)).mkQ ((-1:ℚ)^i.val • duplicate F i (erase F i.castSucc x)) = 0 :=
    (zero_class _).mpr ⟨_,he⟩
  rw [map_smul,smul_eq_zero] at hh
  rw [hh.resolve_left (by exact pow_ne_zero _ (by norm_num)),sub_zero]

theorem improve_down (i : Fin (d+2)) {x : Chains F (d+2)}
    (h : Ready i.val x) (hc : Pure (down F (d+1) x)) :
    down F (d+1) (improve i x) = down F (d+1) x := by
  rw [improve,map_sub]
  have he := congrArg (down F (d+1)) (correction i.castSucc i (Or.inl rfl) h)
  rw [map_add,down_down,duplicate_pure i hc,zero_add,map_smul,eq_comm,smul_eq_zero] at he
  rw [he.resolve_left (by exact pow_ne_zero _ (by norm_num)),sub_zero]

theorem prepare {P : Chains F (d+1) → Prop} (x : Chains F (d+1)) (h : P x)
    (step : ∀ i : Fin (d+1), ∀ z, P z → Ready i.val z → P (improve i z))
    (r : ℕ) (hr : r ≤ d+1) : ∃ z, P z ∧ Ready r z := by
  induction r with
  | zero => exact ⟨x,h,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ r ih =>
    obtain ⟨z,hz,hk⟩ := ih (by omega)
    exact ⟨improve ⟨r,hr⟩ z,step _ _ hz hk,improve_ready ⟨r,hr⟩ hk⟩

theorem normal (x : homology F d) :
    ∃ z : Chains F (d+1), (output F (d+1)).mkQ z = x.val ∧ Pure z := by
  obtain ⟨z,hz⟩ := (output F (d+1)).mkQ_surjective x.val
  have hc : lower F d x.val = 0 := x.prop
  obtain ⟨y,hy,hr⟩ := prepare (P := fun y => (output F (d+1)).mkQ y = x.val) z hz
    (fun i y he hr => (improve_class i hr (show lower F d ((output F (d+1)).mkQ y) = 0 from
      he.symm ▸ hc)).trans he) _ le_rfl
  refine ⟨y,hy,fun i => ?_⟩
  by_cases hi : i = Fin.last (d+1)
  · subst i
    rw [← hy] at hc
    change down F d y = 0 at hc
    rw [ready_end hr,smul_eq_zero] at hc
    exact hc.resolve_left (by exact pow_ne_zero _ (by norm_num))
  exact hr i (Fin.lt_last_iff_ne_last.mpr hi)

theorem normal_fill {x : Chains F (d+1)} (hc : Pure x) (h : (output F (d+1)).mkQ x = 0) :
    ∃ y : Chains F (d+2), Ready (d+2) y ∧ down F (d+1) y = x := by
  obtain ⟨y,hy⟩ := (zero_class x).mp h
  obtain ⟨z,hz,hr⟩ := prepare (P := fun z => down F (d+1) z = x) y hy
    (fun i z he hr => (improve_down i hr (he.symm ▸ hc)).trans he) _ le_rfl
  exact ⟨z,hr,hz⟩

#print axioms improve_class
#print axioms improve_down
#print axioms prepare
#print axioms normal
#print axioms normal_fill

end WeightProof.Horn
