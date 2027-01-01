import TraceWindow

/-!
A simple representation over an algebraically closed field spans the full matrix algebra.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.TraceWords

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


open WeightProof.Grid Stable WeightProof.Integral

variable {q l : ℕ}


open PolyRep WeightProof.Constants WeightProof.Coefficients
open scoped Pointwise

variable [Algebra k F] {f : G →* Single F n} {g : G →* Single F m}

variable {S : Set G} {a b : ℕ}

def action (f : G →* Single F n) : G →* Module.End F (Vec F n) where
  toFun := live f
  map_one' := by
    apply LinearMap.ext
    intro x
    funext i
    change ((f 1).val *ᵥ x) i = x i
    simp
  map_mul' := by
    intro a b
    apply LinearMap.ext
    intro x
    funext i
    change ((f (a*b)).val *ᵥ x) i = ((f a).val *ᵥ ((f b).val *ᵥ x)) i
    rw [map_mul,Units.val_mul,mulVec_mulVec]

def envelope (f : G →* Single F n) :=
  Algebra.adjoin F (Set.range (action f))

theorem simple [NeZero n] (h : Atom (live f) (⊤ : Submodule F (Vec F n))) :
    IsSimpleModule (envelope f) (Vec F n) := by
  apply (isSimpleModule_iff _ _).mpr
  constructor
  intro X
  let Y := X.restrictScalars F
  have hi : Invariant (live f) Y := by
    intro i x hx
    let a : envelope f := ⟨action f i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
    exact X.smul_mem a hx
  by_cases hh : Y = ⊤
  · right
    refine top_unique fun x _ => ?_
    change x ∈ Y
    rw [hh]
    trivial
  · left
    have he := h.2.2 Y (lt_top_iff_ne_top.mpr hh) hi
    refine bot_unique fun x hx => ?_
    have : x ∈ Y := hx
    rwa [he] at this

theorem entire [IsAlgClosed F] [NeZero n]
    (h : Atom (live f) (⊤ : Submodule F (Vec F n))) (B : Module.End F (Vec F n)) :
    B ∈ Submodule.span F (Set.range (action f)) := by
  let := simple h
  let e := Pi.basisFun F (Fin n)
  obtain ⟨a,ha⟩ := density (A := envelope f) B (Set.finite_range e).toFinset
  have he : B = a.val := by
    exact e.ext fun i => ha (e i) (by simp)
  rw [he]
  let W : Submonoid (Module.End F (Vec F n)) :=
    { carrier := Set.range (action f)
      one_mem' := ⟨1,map_one _⟩
      mul_mem' := by
        rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        exact ⟨a*b,map_mul _ _ _⟩ }
  have hc : Submonoid.closure (Set.range (action f)) ≤ W :=
    Submonoid.closure_le.mpr fun _ hx => hx
  have hm : a.val ∈ (envelope f).toSubmodule := a.prop
  change a.val ∈ (Algebra.adjoin F (Set.range (action f))).toSubmodule at hm
  rw [Algebra.adjoin_eq_span] at hm
  exact Submodule.span_mono (show (↑(Submonoid.closure (Set.range (action f))) : Set _) ⊆
    Set.range (action f) from fun _ hx => hc hx) hm

theorem full [IsAlgClosed F] [NeZero n]
    (h : Atom (live f) (⊤ : Submodule F (Vec F n))) : Full f := by
  apply top_unique
  intro B _
  let e := Matrix.toLinAlgEquiv' (R := F) (n := Fin n)
  have he := entire h (e B)
  suffices hh : ∀ X ∈ Submodule.span F (Set.range (action f)),
      e.symm X ∈ Submodule.span F (Set.range fun t => (f t).val) by
    simpa only [e.symm_apply_apply] using hh _ he
  intro X hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul a v _ b => rw [map_smul]; exact Submodule.smul_mem _ _ b
  | mem v hv =>
    obtain ⟨t,rfl⟩ := hv
    change e.symm (e (f t).val) ∈ _
    rw [e.symm_apply_apply]
    exact Submodule.subset_span (Set.mem_range_self t)

#print axioms simple
#print axioms entire
#print axioms full

end WeightProof.TraceWords
