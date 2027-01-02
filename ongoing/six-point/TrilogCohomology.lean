import TrilogCharacters

/-!
The rational Bloch differential and the induced map of kernels.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace WeightProof.Trilog

/- A presentation of the target of the differential by dilogarithm and logarithm relations in the two slots. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {a b c d e x y z u v w : F} {B : k → V} {C : F → V}

variable {P : F → F → V}

variable [Module ℚ V] {T : k → k → V}

def tag (s t : F) : (F × F) →₀ ℚ := Finsupp.single (s,t) 1

inductive PairRel (F : Type) [Field F] : ((F × F) →₀ ℚ) → Prop where
  | left_zero (t : F) : PairRel F (tag 0 t)
  | left_inv (s t : F) (hs : s ≠ 0) : PairRel F (tag s⁻¹ t + tag s t)
  | left_sub (s t : F) : PairRel F (tag (1-s) t + tag s t)
  | left_pent (a b c d e t : F) (p : Pentagon a b c d e) :
      PairRel F (tag a t + tag b t + tag c t + tag d t + tag e t)
  | right_zero (s : F) : PairRel F (tag s 0)
  | right_mul (s x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
      PairRel F (tag s (x*y) - (tag s x + tag s y))
  | right_neg (s x : F) : PairRel F (tag s (-x) - tag s x)

def pairLaws (F : Type) [Field F] : Submodule ℚ ((F × F) →₀ ℚ) :=
  Submodule.span ℚ {u | PairRel F u}

abbrev B2Log (F : Type) [Field F] := ((F × F) →₀ ℚ) ⧸ pairLaws F

def bi (s t : F) : B2Log F := (pairLaws F).mkQ (tag s t)

theorem bilinear_test (L : ((F × F) →₀ ℚ) →ₗ[ℚ] V) :
    pairLaws F ≤ LinearMap.ker L ↔ SymbolPair (fun s t => L (tag s t)) := by
  rw [pairLaws,Submodule.span_le]
  change (∀ ⦃u⦄, PairRel F u → L u = 0) ↔ _
  constructor
  · intro h
    refine ⟨⟨funext (fun t => h (.left_zero t)),?_,?_,?_⟩,fun s => h (.right_zero s),?_,?_⟩
    · intro s hs
      funext t
      simpa only [map_add,add_eq_zero_iff_eq_neg,Pi.neg_apply] using h (.left_inv s t hs)
    · intro s
      funext t
      simpa only [map_add,add_eq_zero_iff_eq_neg,Pi.neg_apply] using h (.left_sub s t)
    · intro a b c d e p
      unfold PentSum
      funext t
      simpa only [map_add,Pi.add_apply,Pi.zero_apply] using h (.left_pent a b c d e t p)
    · intro s x y hx hy
      simpa only [map_add,map_sub,sub_eq_zero] using h (.right_mul s x y hx hy)
    · intro s x
      simpa only [map_sub,sub_eq_zero] using h (.right_neg s x)
  · intro h u hu
    cases hu with
    | left_zero t => exact congrFun h.first.zero t
    | left_inv s t hs =>
      rw [map_add,add_eq_zero_iff_eq_neg]
      exact congrFun (h.first.inv s hs) t
    | left_sub s t =>
      rw [map_add,add_eq_zero_iff_eq_neg]
      exact congrFun (h.first.sub s) t
    | left_pent a b c d e t p =>
      simp only [map_add]
      exact congrFun (h.first.pent _ _ _ _ _ p) t
    | right_zero s => exact h.zero s
    | right_mul s x y hx hy => rw [map_sub,map_add,sub_eq_zero]; exact h.mul s x y hx hy
    | right_neg s x => rw [map_sub,sub_eq_zero]; exact h.neg s x

theorem bi_valid (F : Type) [Field F] : SymbolPair (bi : F → F → B2Log F) := by
  apply (bilinear_test (pairLaws F).mkQ).mp
  intro u hu
  exact (Submodule.Quotient.mk_eq_zero _).mpr hu

end

/- The rational Bloch differential and the induced map of kernels. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {R : Place F k} {a b c d e x y z u v w : F} {B : k → V} {C : F → V}

variable {P : F → F → V}

variable [Module ℚ V] {T : k → k → V}

def evalPair (h : SymbolPair P) : B2Log F →ₗ[ℚ] V :=
  (pairLaws F).liftQ (Finsupp.linearCombination ℚ (Function.uncurry P)) ((bilinear_test _).mpr (by
    simp only [tag,Finsupp.linearCombination_single,one_smul]
    exact h))

theorem eval_bi (h : SymbolPair P) (s t : F) : evalPair h (bi s t) = P s t := by
  rw [bi,Submodule.mkQ_apply,evalPair,Submodule.liftQ_apply,tag,
    Finsupp.linearCombination_single,one_smul]
  rfl

def delta (F : Type) [Field F] : B3 F ℚ →ₗ[ℚ] B2Log F := descend (onDiag_valid (bi_valid F))

theorem delta_symbol (x : F) : delta F (symbol ℚ x) = bi x x := by
  rw [delta,descend_symbol,onDiag]

def H1 (F : Type) [Field F] : Submodule ℚ (B3 F ℚ) := LinearMap.ker (delta F)

theorem compatible (R : Place F k) :
    ∃ r : B2Log F →ₗ[ℚ] B2Log k, r.comp (delta F) = (delta k).comp (specialize ℚ R) := by
  obtain ⟨P,hP,h⟩ := paired_pullback R (bi_valid k)
  refine ⟨evalPair hP,?_⟩
  apply symbol_ext
  intro x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,delta_symbol,eval_bi,on_symbol]
  change onDiag P x = _
  rw [h]
  by_cases hx : R.ok x
  · rw [sp,sp,ite_eq_left hx,ite_eq_left hx,delta_symbol,onDiag]
  · rw [sp,sp,ite_eq_right hx,ite_eq_right hx,map_zero]

theorem closed_specializes (R : Place F k) {u : B3 F ℚ} (hu : u ∈ H1 F) :
    specialize ℚ R u ∈ H1 k := by
  obtain ⟨r,h⟩ := compatible R
  change delta F u = 0 at hu
  change delta k (specialize ℚ R u) = 0
  rw [← LinearMap.comp_apply,← h,LinearMap.comp_apply,hu,map_zero]

def onH1 (R : Place F k) : H1 F →ₗ[ℚ] H1 k :=
  ((specialize ℚ R).domRestrict (H1 F)).codRestrict (H1 k) (fun u => closed_specializes R u.property)

theorem cohomology_split {f : k →+* F} {R : Place F k}
    (h : ∀ t, At R (f t) t) : (onH1 R).comp (onH1 (embedding f)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun (section_split ℚ h) x.val

end

#print axioms bilinear_test
#print axioms bi_valid
#print axioms eval_bi
#print axioms delta_symbol
#print axioms compatible
#print axioms closed_specializes
#print axioms cohomology_split

end WeightProof.Trilog
