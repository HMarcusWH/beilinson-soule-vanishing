import WordFiltration

/-!
A single pair of diagrams bounds the trace difference on all words.
The subquotient assertion on the sides also applies to characters defined
with multiplicities in positive characteristic.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I J V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def addArrow (A : I → V ≃ₗ[k] V) : Option I → V ≃ₗ[k] V
  | none => LinearEquiv.refl k V
  | some i => A i

def character (A : I → V ≃ₗ[k] V) (w : Path I) : k :=
  LinearMap.trace k V (travel A w).toLinearMap

def WordBoundary (f : Path I → k) (U Z : Option I → W ≃ₗ[k] W) : Prop :=
  (∀ w : Path I, character Z (rename some w) - character U (rename some w) = f w) ∧
  (∀ i : I, ∀ w : Path (Option I), avoid (some i) w → character Z w = character U w)

variable {A B : I → V ≃ₗ[k] V} {L M : I → Submodule k V}

theorem chart_injective (L : I → Submodule k V) :
    Function.Injective (chart (pieces L)) := by
  have he : pieces L ∅ = ⊥ := by simp [pieces]
  have hx (x : V) : chart (pieces L) x ∅ = x := by
    have hh := cut_defect (pieces L ∅) x
    rw [he,Submodule.mem_bot,sub_eq_zero] at hh
    change cut (pieces L ∅) x = x
    rw [he,← hh]
  intro x y heq
  rw [← hx x,heq,hx]

theorem old_loop (h : Layers A B L M) (w : Path I) :
    Bridge (chart (pieces L)) (chart (pieces L)) (travel A w) (travel B w)
      (travel (addArrow (standard h)) (rename some w))
      (travel (addArrow (lifted h)) (rename some w)) := by
  rw [travel_rename,travel_rename]
  exact bridge_loop (s := chart (pieces L)) (t := chart (pieces M))
    (F := standard h) (G := lifted h)
    (fun j => bridge_perturb (standard_compat h j) (delta_chart h j)) w

theorem side_loop (h : Layers A B L M) (i : I) {w : Path (Option I)} (hw : avoid (some i) w) :
    Neutral (limits k i V)
      (travel (addArrow (standard h)) w) (travel (addArrow (lifted h)) w) := by
  apply neutral_loop _ hw
  rintro (_|j) hj
  · exact neutral_refl _
  · exact lifted_neutral h (fun e => hj (congrArg some e))

theorem trace_boundary [Finite I] [FiniteDimensional k V] (h : Layers A B L M) :
    WordBoundary (fun w => character B w - character A w)
      (addArrow (standard h)) (addArrow (lifted h)) := by
  let _ := Fintype.ofFinite I
  exact ⟨fun w => bridge_trace (old_loop h w),
    fun i w hw => neutral_trace (side_loop h i hw)⟩

#print axioms chart_injective
#print axioms old_loop
#print axioms side_loop
#print axioms trace_boundary

end WeightProof.Recognizable
