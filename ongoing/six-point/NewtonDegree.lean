import NewtonCopies

/-!
A common eigenspace decomposition for every positive block multiplicity.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Newton

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}

theorem amplify_symbol (hd : 0 < d) (f : G →* Single F n) (x : Hom G d) (j : ℕ) :
    symbol (copies f j) x = (j:ℚ) • symbol f x := by
  induction j with
  | zero =>
    rw [copies,symbol_apply,fwd_one hd,LinearMap.zero_apply,map_zero,map_zero,
      Nat.cast_zero,zero_smul]
  | succ j ih =>
    rw [copies,symbol_join hd,ih,Nat.cast_succ,add_smul,one_smul]

theorem amplify_prim (hd : 0 < d) (j : ℕ) (x : K F d) :
    amplify F d j (includePrim F d x) = (j:ℚ) • includePrim F d x := by
  obtain ⟨n,_,x,rfl⟩ := Stable.cover 0 x
  have he := congrArg (includePrim F d) (amplify_symbol hd (MonoidHom.id _) x.val j)
  rw [symbol_primitive hd,symbol_primitive hd,map_smul] at he
  unfold Integral.value at he
  rw [prim_apply,prim_apply,pfwd_id] at he
  rw [prim_apply,amplify_apply]
  exact he

def Multi (i : ℕ) (x : Space F d) : Prop :=
  double F d x = (2:ℚ)^i • x ∧ ∀ j : ℕ, amplify F d j x = (j:ℚ)^i • x

def degrees (F : Type) [Field F] (d : ℕ) : Submodule ℚ (Space F d) :=
  Submodule.span ℚ {x | ∃ i, 0 < i ∧ i ≤ d ∧ Multi i x}

theorem multi_merge (e : p+q=d) {x : Space F p} {y : Space F q}
    (hx : Multi i x) (hy : Multi j y) :
    Multi (i+j) (merge F d (both F e x y)) := by
  constructor
  · rw [double_merge,double_cross,hx.1,hy.1,map_smul (both _ _),LinearMap.smul_apply,
      map_smul,map_smul,map_smul,smul_smul,pow_add]
  intro k
  rw [amplify_merge,hx.2,hy.2,map_smul (both _ _),LinearMap.smul_apply,
    map_smul,map_smul,map_smul,smul_smul,pow_add]

def removeOne (F : Type) [Field F] (d : ℕ) : Space F d →ₗ[ℚ] Space F d :=
  double F d - (2:ℚ) • LinearMap.id

theorem multi_solve (hi : 1 < i) (hin : i ≤ d) {x : Space F d} (he : Multi i x) :
    x ∈ (degrees F d).map (removeOne F d) := by
  have hn : (2:ℚ)^i - 2 ≠ 0 := by
    simpa only [pow_one] using power_ne (i := i) (j := 1) (by omega)
  refine ⟨((2:ℚ)^i - 2)⁻¹ • x,(degrees F d).smul_mem _
    (Submodule.subset_span ⟨i,by omega,hin,he⟩),?_⟩
  rw [map_smul,removeOne,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    he.1,← sub_smul,inv_smul_smul₀ hn]

theorem merge_solve (e : p+q=d) {x : Space F p} {y : Space F q}
    (hx : x ∈ degrees F p) (hy : y ∈ degrees F q) :
    merge F d (both F e x y) ∈ (degrees F d).map (removeOne F d) := by
  let W := (degrees F d).map (removeOne F d)
  let Y : Space F p →ₗ[ℚ] Space F d := (merge F d).comp ((both F e).flip y)
  suffices hh : degrees F p ≤ W.comap Y from hh hx
  refine Submodule.span_le.mpr ?_
  rintro a ⟨i,hi,hip,ha⟩
  suffices hh : degrees F q ≤ W.comap ((merge F d).comp (both F e a)) from hh hy
  refine Submodule.span_le.mpr ?_
  rintro b ⟨j,hj,hjq,hb⟩
  exact multi_solve (by omega) (by omega) (multi_merge e ha hb)

set_option maxHeartbeats 650000 in
theorem all_degrees (F : Type) [Field F] (hd : 0 < d) :
    ∀ x : Space F d, x ∈ degrees F d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x
    have hh : merge F d (reduced F d x) ∈ (degrees F d).map (removeOne F d) := by
      refine Submodule.mem_comap.mp (reduced_into hd
        (((degrees F d).map (removeOne F d)).comap (merge F d)) ?_ x)
      intro p q e hp hq a b
      rw [Submodule.mem_comap]
      exact merge_solve e (ih p (by omega) hp a) (ih q (by omega) hq b)
    obtain ⟨y,hy,he⟩ := hh
    rw [merge_reduced] at he
    have he' : removeOne F d (x-y) = 0 := by rw [map_sub,he];exact sub_self _
    rw [removeOne,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply] at he'
    obtain ⟨z,hz⟩ := (primitive_eigen hd _).mp (sub_eq_zero.mp he')
    have hz' : includePrim F d z ∈ degrees F d :=
      Submodule.subset_span ⟨1,by omega,hd,
        by rw [pow_one,double_primitive],fun j => by rw [pow_one,amplify_prim hd]⟩
    rw [hz] at hz'
    simpa using (degrees F d).add_mem hz' hy

#print axioms amplify_symbol
#print axioms amplify_prim
#print axioms multi_merge
#print axioms multi_solve
#print axioms merge_solve
#print axioms all_degrees

end WeightProof.Newton
