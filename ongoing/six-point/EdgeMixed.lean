import EdgeCorrect

/-!
Mixed terms with one line factor already occur on the determinant-one group in rank d-1.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.BoundaryDegree

open PolyRep Stable WeightProof.Integral WeightProof.Grid WeightProof.Polar
variable {F : Type} [Field F]


variable {G H : Type} [Group G] [Group H] {d w n m p q : ℕ}

open WeightProof.OneCycle WeightProof.Frame WeightProof.Newton Matrix

theorem shorten_symbol [Infinite F] (e : p+q=d) (hd : 3 ≤ d) (hp : 0 < p) (hq : 0 < q)
    (z : K F q) :
    ∃ (k : ℕ) (_ : k < d-1) (v : Level F q k), symbol (MonoidHom.id _) v = z := by
  by_cases hh : 2 ≤ q
  · obtain ⟨v,hv⟩ := project_surj hh z
    exact ⟨q-1,by omega,v,hv⟩
  obtain ⟨v,hv⟩ := stable_surj hq (by omega : q ≤ 1) (includePrim F q z)
  refine ⟨1,by omega,v,?_⟩
  rw [symbol_apply,fwd_id,hv,project_primitive hq]

theorem inside_product [Infinite F] (hd : 3 ≤ d) (hw : w ≠ d)
    (e : p+q=d) (hp : 0 < p) (hq : 0 < q)
    (u : Level F p 1) (z : K F q) :
    pick F d w (product F e hp hq (project F p (put 1 u)) z) ∈ inside F (d-1) d w := by
  obtain ⟨k,hk,v,rfl⟩ := shorten_symbol e hd hp hq z
  rw [symbol_apply,fwd_id,pick_product]
  exact smaller (by omega) hw (by simpa using hk) _ _

theorem inside_mixed [Infinite F] (hd : 3 ≤ d) (hw : w ≠ d)
    (e : p+q=d) (hp : 0 < p) (hq : 0 < q)
    (u : Level F p 1) (v : Level F q n) :
    detect w (kronGL F 1 n) (cross e u v) ∈ inside F (d-1) d w := by
  rw [← pick_product e hp hq]
  exact inside_product hd hw e hp hq _ _

theorem line_difference [Infinite F] (hd : 3 ≤ d) (hw : w ≠ d)
    (g : G →* Single F 1) (f : G →* Single F n) (x : Hom G d) :
    detect w (tens g f) x - detect w f x ∈ inside F (d-1) d w := by
  have hp : 0 < d := by omega
  have ht := mixed_span g f hp
    ((inside F (d-1) d w).comap (detect w (kronGL F 1 n)))
    (fun p q e hp hq u v => inside_mixed hd hw e hp hq u v) x
  rw [Submodule.mem_comap,map_sub,map_sub,detect_comp,detect_comp,detect_comp] at ht
  change detect w (tens g f) x - pick F d w (bil x g (1 : G →* Single F n)) -
    pick F d w (bil x (1 : G →* Single F 1) f) ∈ _ at ht
  rw [bil_symm x 1,bil_trivial hp,bil_trivial hp,map_smul,map_smul,
    ← detect_apply,rank_one_vanish hp hw,smul_zero,sub_zero,Nat.cast_one,one_smul] at ht
  exact ht

#print axioms shorten_symbol
#print axioms inside_product
#print axioms inside_mixed
#print axioms line_difference

end WeightProof.BoundaryDegree
