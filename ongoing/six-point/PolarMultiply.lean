import PolarIdentity
import PolarProduct

/-!
Adams operations preserve the product on stable primitive homology.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Polar

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


open Grid

theorem symbol_surjective (hd : 0 < d) (x : K F d) :
    ∃ (n : ℕ) (y : Level F d n), symbol (MonoidHom.id (Single F n)) y = x := by
  obtain ⟨n,y,he⟩ := full_cover (includePrim F d x)
  exact ⟨n,y,by rw [symbol_apply,fwd_id,he,project_primitive hd]⟩

theorem product_psi (e : p+q=d) (hp : 0 < p) (hq : 0 < q) (x : K F p) (y : K F q) :
    Integral.psi F d (product F e hp hq x y) =
      product F e hp hq (Integral.psi F p x) (Integral.psi F q y) := by
  obtain ⟨n,x,rfl⟩ := symbol_surjective hp x
  obtain ⟨m,y,rfl⟩ := symbol_surjective hq y
  rw [symbol_psi hp,symbol_psi hq,product_symbol,psi_bil (by omega)]
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,product_symbol]
  rfl

theorem product_eigen (e : p+q=d) (hp : 0 < p) (hq : 0 < q) {i j : ℕ}
    {x : K F p} {y : K F q} (hx : Integral.psi F p x = (2:ℚ)^i • x)
    (hy : Integral.psi F q y = (2:ℚ)^j • y) :
    Integral.psi F d (product F e hp hq x y) = (2:ℚ)^(i+j) • product F e hp hq x y := by
  rw [product_psi,hx,hy,map_smul (product F e hp hq),LinearMap.smul_apply,map_smul,smul_smul,pow_add]

theorem pick_product (e : p+q=d) (hp : 0 < p) (hq : 0 < q)
    (x : Level F p n) (y : Level F q m) :
    pick F d r (product F e hp hq (project F p (put n x)) (project F q (put m y))) =
      detect r (kronGL F n m) (cross e x y) := by
  rw [product_project,pairing_apply,raw_apply,detect_apply]

#print axioms symbol_surjective
#print axioms product_psi
#print axioms product_eigen
#print axioms pick_product

end WeightProof.Polar
