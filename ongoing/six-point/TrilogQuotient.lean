import TrilogIdentity
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
Specialization and split injections on the presented trilogarithm module.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace WeightProof.Trilog

/- The presentation by zero, inversion, the three-term and 22-term relations, with arbitrary coefficients. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {A : Type} [Ring A] [Module A V]

def Valid (B : F → V) : Prop := Simple B ∧ R22 B

def raw (A : Type) [Ring A] (x : F) : F →₀ A := Finsupp.single x 1

def defect (B : F → V) (x y z u v w : F) : V :=
  B (-x*y*z) + positive B x y z u w + positive B y z x v u + positive B z x y w v -
    (negative B y z u w + negative B z x v u + negative B x y w v + 3 • B 1)

inductive Relation (F A : Type) [Field F] [Ring A] : (F →₀ A) → Prop where
  | zero : Relation F A (raw A 0)
  | inv (x : F) (hx : x ≠ 0) : Relation F A (raw A x⁻¹ - raw A x)
  | tri (x : F) (hx : x ≠ 0) (hn : x ≠ 1) :
      Relation F A (raw A x + raw A (1-x) + raw A (1-1/x) - raw A 1)
  | main (x y z : F) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
      (hu : U x z ≠ 0) (hv : U y x ≠ 0) (hw : U z y ≠ 0) :
      Relation F A (defect (raw A) x y z (U x z) (U y x) (U z y))

def laws (F A : Type) [Field F] [Ring A] : Submodule A (F →₀ A) :=
  Submodule.span A {u | Relation F A u}

abbrev B3 (F A : Type) [Field F] [Ring A] := (F →₀ A) ⧸ laws F A

def symbol (A : Type) [Ring A] (x : F) : B3 F A := (laws F A).mkQ (raw A x)

theorem map_defect (L : (F →₀ A) →ₗ[A] V) (x y z u v w : F) :
    L (defect (raw A) x y z u v w) = 0 ↔ cyclic (L ∘ raw A) x y z u v w := by
  simp only [defect,cyclic,positive,negative,map_sub,map_add,map_nsmul,Function.comp_apply,
    sub_eq_zero]

theorem relation_test (L : (F →₀ A) →ₗ[A] V) :
    laws F A ≤ LinearMap.ker L ↔ Valid (L ∘ raw A) := by
  rw [laws,Submodule.span_le]
  change (∀ ⦃u⦄, Relation F A u → L u = 0) ↔ _
  constructor
  · intro h
    refine ⟨⟨h .zero,?_,?_⟩,?_⟩
    · intro x hx
      simpa only [map_sub,sub_eq_zero,Function.comp_apply] using h (.inv x hx)
    · intro x hx hn
      simpa only [map_sub,map_add,sub_eq_zero,Function.comp_apply] using h (.tri x hx hn)
    · intro x y z hx hy hz hu hv hw
      exact (map_defect L _ _ _ _ _ _).mp (h (.main x y z hx hy hz hu hv hw))
  · rintro ⟨hs,hm⟩ u hu
    cases hu with
    | zero => exact hs.zero
    | inv x hx => rw [map_sub,sub_eq_zero]; exact hs.inv x hx
    | tri x hx hn => rw [map_sub,map_add,map_add,sub_eq_zero]; exact hs.three x hx hn
    | main x y z hx hy hz hu hv hw =>
      exact (map_defect L _ _ _ _ _ _).mpr (hm x y z hx hy hz hu hv hw)

theorem symbol_valid (F A : Type) [Field F] [Ring A] : Valid (symbol A : F → B3 F A) := by
  apply (relation_test (laws F A).mkQ).mp
  intro u hu
  exact (Submodule.Quotient.mk_eq_zero _).mpr hu

end

/- Linear specialization out of the presented module and its values on generators. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {A : Type} [Ring A] [Module A V]

def descend {B : F → V} (h : Valid B) : B3 F A →ₗ[A] V :=
  (laws F A).liftQ (Finsupp.linearCombination A B) ((relation_test _).mpr (by
    have e : (Finsupp.linearCombination A B) ∘ raw A = B := by
      funext x
      simp only [Function.comp_apply,raw,Finsupp.linearCombination_single,one_smul]
    rw [e]
    exact h))

theorem descend_symbol {B : F → V} (h : Valid B) (x : F) : descend h (symbol A x) = B x := by
  rw [symbol,Submodule.mkQ_apply,descend,Submodule.liftQ_apply,raw,
    Finsupp.linearCombination_single,one_smul]

theorem symbol_ext {f g : B3 F A →ₗ[A] V} (h : ∀ x : F, f (symbol A x) = g (symbol A x)) :
    f = g := by
  apply Submodule.linearMap_qext
  apply Finsupp.lhom_ext
  intro x t
  have he : Finsupp.single x t = t • raw A x := by
    rw [raw,Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [he,map_smul,map_smul]
  exact congrArg (t • ·) (h x)

def specialize (A : Type) [Ring A] (R : Place F k) : B3 F A →ₗ[A] B3 k A :=
  let h := symbol_valid k A
  descend (B := sp R (symbol A)) ⟨simple_specializes h.1 R,sp22 R h.1 h.2⟩

theorem on_symbol (A : Type) [Ring A] (R : Place F k) (x : F) :
    specialize A R (symbol A x) = sp R (symbol A) x := by
  dsimp only [specialize]
  apply descend_symbol

theorem at_symbol (A : Type) [Ring A] {R : Place F k} {x : F} {s : k} (h : At R x s) :
    specialize A R (symbol A x) = symbol A s :=
  (on_symbol A R x).trans (sp_at _ h)

end

/- A section of the residue homomorphism gives a split injection on the presented modules. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

variable {A : Type} [Ring A] [Module A V]

def embedding (f : k →+* F) : Place k F where
  ok _ := True
  r := f
  total _ := Or.inl trivial
  zero := ⟨trivial,map_zero f⟩
  one := ⟨trivial,map_one f⟩
  add _ _ := ⟨trivial,map_add f _ _⟩
  mul _ _ := ⟨trivial,map_mul f _ _⟩
  neg _ := ⟨trivial,map_neg f _⟩
  inv _ _ := ⟨trivial,map_inv₀ f _⟩

def extend (A : Type) [Ring A] (f : k →+* F) : B3 k A →ₗ[A] B3 F A := specialize A (embedding f)

theorem extend_symbol (A : Type) [Ring A] (f : k →+* F) (x : k) :
    extend A f (symbol A x) = symbol A (f x) :=
  at_symbol A (R := embedding f) (x := x) ⟨trivial,rfl⟩

theorem section_split (A : Type) [Ring A] {f : k →+* F} {R : Place F k}
    (h : ∀ t, At R (f t) t) : (specialize A R).comp (extend A f) = LinearMap.id := by
  apply symbol_ext
  intro t
  rw [LinearMap.comp_apply,extend_symbol,at_symbol A (h t),LinearMap.id_apply]

theorem section_injective (A : Type) [Ring A] {f : k →+* F} {R : Place F k}
    (h : ∀ t, At R (f t) t) : Function.Injective (extend A f) := by
  apply Function.LeftInverse.injective (g := specialize A R)
  intro x
  exact LinearMap.congr_fun (section_split A h) x

end

/- Construct the input place directly from a valuation subring and its residue homomorphism. -/
section
variable {F k V : Type} [Field F] [Field k] [AddCommGroup V]

def residueValue (S : Subring F) (f : S →+* k) (x : F) : k := if h : x ∈ S then f ⟨x,h⟩ else 0

theorem residueValue_apply {S : Subring F} (f : S →+* k) {x : F} (hx : x ∈ S) :
    residueValue S f x = f ⟨x,hx⟩ := dite_eq_left hx

theorem residueValue_inv {S : Subring F} (f : S →+* k) (hloc : ∀ t, f t ≠ 0 → IsUnit t)
    {x : F} (h : x ∈ S) (hx : residueValue S f x ≠ 0) :
    x⁻¹ ∈ S ∧ residueValue S f x⁻¹ = (residueValue S f x)⁻¹ := by
  rw [residueValue_apply f h] at hx ⊢
  obtain ⟨y,hy⟩ := (hloc ⟨x,h⟩ hx).exists_right_inv
  have he : x * (y : F) = 1 := congrArg Subtype.val hy
  rw [eq_inv_of_mul_eq_one_right he |>.symm,residueValue_apply f y.property]
  exact ⟨y.property,eq_inv_of_mul_eq_one_right (by rw [← map_mul,hy,map_one])⟩

def from_ring (S : Subring F) (total : ∀ x : F, x ∈ S ∨ x⁻¹ ∈ S) (f : S →+* k)
    (hloc : ∀ t, f t ≠ 0 → IsUnit t) : Place F k where
  ok x := x ∈ S
  r := residueValue S f
  total := total
  zero := ⟨S.zero_mem,(residueValue_apply f S.zero_mem).trans (map_zero f)⟩
  one := ⟨S.one_mem,(residueValue_apply f S.one_mem).trans (map_one f)⟩
  add {x y} hx hy := by
    refine ⟨S.add_mem hx hy,?_⟩
    rw [residueValue_apply f (S.add_mem hx hy),residueValue_apply f hx,residueValue_apply f hy,← map_add]
    rfl
  neg {x} hx := by
    refine ⟨S.neg_mem hx,?_⟩
    rw [residueValue_apply f (S.neg_mem hx),residueValue_apply f hx,← map_neg]
    rfl
  mul {x y} hx hy := by
    refine ⟨S.mul_mem hx hy,?_⟩
    rw [residueValue_apply f (S.mul_mem hx hy),residueValue_apply f hx,residueValue_apply f hy,← map_mul]
    rfl
  inv := residueValue_inv f hloc

end

#print axioms map_defect
#print axioms relation_test
#print axioms symbol_valid
#print axioms descend_symbol
#print axioms symbol_ext
#print axioms on_symbol
#print axioms at_symbol
#print axioms extend_symbol
#print axioms section_split
#print axioms section_injective
#print axioms residueValue_apply
#print axioms residueValue_inv

end WeightProof.Trilog
