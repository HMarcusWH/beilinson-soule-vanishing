import WordTrace

/-!
A rational diagram quotient. Impose only a relation from common quotient
diagrams. This relation holds in the Grothendieck group of representations
and retains multiplicities in positive characteristic.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I J V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

structure Model (k I : Type) [Field k] where
  space : Type
  [add : AddCommGroup space]
  [modu : Module k space]
  [fin : FiniteDimensional k space]
  maps : I → space ≃ₗ[k] space

def generator [FiniteDimensional k V] (A : I → V ≃ₗ[k] V) : Model k I →₀ ℚ :=
  Finsupp.single { space := V, maps := A } 1

def common (A B : I → V ≃ₗ[k] V) (F G : I → W ≃ₗ[k] W)
    (s t : V →ₗ[k] W) : Prop :=
  Function.Injective s ∧ Function.Injective t ∧ ∀ j,
    (∀ x, F j (s x) = t (A j x)) ∧ (∀ x, G j (s x) = t (B j x)) ∧
      ∀ w, G j w - F j w ∈ LinearMap.range t

def laws (k I : Type) [Field k] : Submodule ℚ (Model k I →₀ ℚ) :=
  Submodule.span ℚ {z | ∃ (X Y : Type) (_ : AddCommGroup X) (_ : Module k X)
      (_ : FiniteDimensional k X) (_ : AddCommGroup Y) (_ : Module k Y)
      (_ : FiniteDimensional k Y) (A B : I → X ≃ₗ[k] X) (F G : I → Y ≃ₗ[k] Y)
      (s t : X →ₗ[k] Y), common A B F G s t ∧
      generator G - generator F - (generator B - generator A) = z}

abbrev Classes (k I : Type) [Field k] := (Model k I →₀ ℚ) ⧸ laws k I

def diagram [FiniteDimensional k V] (A : I → V ≃ₗ[k] V) : Classes k I :=
  (laws k I).mkQ (generator A)

theorem common_eq [FiniteDimensional k V] [FiniteDimensional k W]
    {A B : I → V ≃ₗ[k] V} {F G : I → W ≃ₗ[k] W}
    {s t : V →ₗ[k] W} (h : common A B F G s t) :
    diagram G - diagram F = diagram B - diagram A := by
  rw [← sub_eq_zero,diagram,diagram,diagram,diagram,← map_sub,← map_sub,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span
    ⟨V,W,_,_,_,_,_,_,A,B,F,G,s,t,h,rfl⟩)

def onPart {L : Submodule k V} {a b : V ≃ₗ[k] V} (h : Neutral L a b) : L ≃ₗ[k] L where
  toFun x := ⟨a x,h.1 _ x.property⟩
  invFun x := ⟨a.symm x,h.2.1 _ x.property⟩
  left_inv x := Subtype.ext (a.symm_apply_apply x)
  right_inv x := Subtype.ext (a.apply_symm_apply x)
  map_add' x y := Subtype.ext (map_add a (x : V) (y : V))
  map_smul' c x := Subtype.ext (map_smul a c (x : V))

theorem neutral_eq [FiniteDimensional k V] {F G : I → V ≃ₗ[k] V}
    {L : Submodule k V} (h : ∀ j, Neutral L (F j) (G j)) :
    diagram G = diagram F := by
  let R : I → L ≃ₗ[k] L := fun j => onPart (h j)
  have hc : common R R F G L.subtype L.subtype := by
    refine ⟨Subtype.val_injective,Subtype.val_injective,fun j => ⟨fun _ => rfl,?_,?_⟩⟩
    · exact fun x => (h j).2.2.1 _ x.property
    · exact fun w => ⟨⟨_,(h j).2.2.2 w⟩,rfl⟩
  exact sub_eq_zero.mp ((common_eq hc).trans (sub_self _))

#print axioms common_eq
#print axioms neutral_eq

end WeightProof.Recognizable
