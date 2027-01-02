import TwoMixed

/-!
The primitive symbol of a special rank-two representation has weight two in degree two. In degree four only one additional eigenvalue is possible.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.TwoTerm

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton

variable {f : G →* Single F 2}

theorem first_power (hf : Special f) (x : Hom G 1) :
    Integral.psi F 1 (symbol f x) = (4:ℚ) • symbol f x := by
  apply sub_eq_zero.mp
  exact (Submodule.mem_bot ℚ).mp (correction (by decide) hf ⊥
    (fun p q e hp hq _ _ => by omega) x)

theorem no_first [Infinite F] (hf : Special f) (x : Hom G 1) : symbol f x = 0 := by
  have he : Integral.psi F 1 (symbol f x) = (2:ℚ)^2 • symbol f x := by
    norm_num
    exact first_power hf x
  exact pick_detects he (pick_band (absolute_band (by decide) _) (by decide))

theorem second_power [Infinite F] (hf : Special f) (x : Hom G 2) :
    Integral.psi F 2 (symbol f x) = (4:ℚ) • symbol f x := by
  apply sub_eq_zero.mp
  apply (Submodule.mem_bot ℚ).mp
  refine correction (by decide) hf ⊥ ?_ x
  intro p q e hp hq u v
  obtain rfl : p = 1 := by omega
  rw [no_first hf,map_zero,LinearMap.zero_apply]
  exact Submodule.zero_mem _

theorem fourth_correction [Infinite F] (hf : Special f) (x : Hom G 4) :
    let a := Integral.psi F 4 (symbol f x) - (4:ℚ) • symbol f x
    Integral.psi F 4 a = (16:ℚ) • a := by
  let W := LinearMap.ker (Integral.psi F 4 - (16:ℚ) • LinearMap.id)
  refine sub_eq_zero.mp (show _ ∈ W from correction (by decide) hf W ?_ x)
  intro p q e hp hq u v
  rcases (show p = 1 ∨ q = 1 ∨ (p = 2 ∧ q = 2) by omega) with rfl|rfl|⟨rfl,rfl⟩
  · rw [no_first hf,map_zero,LinearMap.zero_apply]
    exact W.zero_mem
  · rw [no_first hf,map_zero]
    exact W.zero_mem
  show Integral.psi F 4 _ - (16:ℚ) • _ = 0
  rw [product_psi,second_power hf,second_power hf,LinearMap.id_apply,
    map_smul (product F e hp hq),LinearMap.smul_apply,
    map_smul,smul_smul,show (4:ℚ)*4 = 16 by norm_num,sub_self]

theorem fourth_power [Infinite F] (hf : Special f) (x : Hom G 4) :
    let b := (16:ℚ) • symbol f x - symbol (tens f f) x
    Integral.psi F 4 b = (2:ℚ)^2 • b := by
  have hh := fourth_correction hf x
  dsimp only at hh ⊢
  rw [map_sub,map_smul,smul_sub,smul_smul,sub_eq_iff_eq_add] at hh
  rw [tensor_psi (by decide) hf,map_sub,map_smul,hh]
  module

theorem fourth_iff [Infinite F] (hf : Special f) (x : Hom G 4) :
    (16:ℚ) • symbol f x - symbol (tens f f) x = 0 ↔ detect 2 f x = 0 := by
  have hm := fourth_power hf x
  have hh : pick F 4 2 ((16:ℚ) • symbol f x - symbol (tens f f) x) =
      (12:ℚ) • detect 2 f x := by
    rw [tensor_psi (by decide) hf,map_sub,map_smul,pick_psi,detect_apply,← sub_smul]
    norm_num
  constructor
  · intro he
    rw [he,map_zero] at hh
    exact (smul_eq_zero.mp hh.symm).resolve_left (by norm_num)
  intro he
  exact pick_detects hm (by rw [hh,he,smul_zero])

#print axioms first_power
#print axioms no_first
#print axioms second_power
#print axioms fourth_correction
#print axioms fourth_power
#print axioms fourth_iff

end WeightProof.TwoTerm
