import WordPerturb

/-!
The hypothesis only involves the two given diagrams. Each deletion has a
two-step filtration shared by both diagrams, with literally equal maps
on the two subquotients. No compatibility among the filtrations is assumed.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I J V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def Layers (A B : I → V ≃ₗ[k] V) (L M : I → Submodule k V) : Prop :=
  ∀ i j, j ≠ i →
    (∀ x ∈ L i, A j x ∈ M i) ∧ (∀ x ∈ M i, (A j).symm x ∈ L i) ∧
    (∀ x ∈ L i, B j x = A j x) ∧ ∀ x, B j x - A j x ∈ M i

variable {A B : I → V ≃ₗ[k] V} {L M : I → Submodule k V}

def pieces (L : I → Submodule k V) (s : Set I) : Submodule k V :=
  ⨆ i ∈ s, L i

theorem pieces_le {s : Set I} {p : Submodule k V} (h : ∀ i ∈ s, L i ≤ p) :
    pieces L s ≤ p :=
  iSup_le fun i => iSup_le fun hi => h i hi

theorem le_pieces {s : Set I} {i : I} (hi : i ∈ s) : L i ≤ pieces L s :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem pieces_mono (L : I → Submodule k V) : Monotone (pieces L) :=
  fun _ _ h => pieces_le fun _ hi => le_pieces (h hi)

theorem pieces_go (h : Layers A B L M) (j : I) :
    Faces (pieces L) (pieces M) j (A j) := by
  intro s hj
  have hh : pieces L s ≤ (pieces M s).comap (A j).toLinearMap :=
    pieces_le fun i hi _ hx => le_pieces hi ((h i j (fun e => hj (e.symm ▸ hi))).1 _ hx)
  exact fun _ hx => hh hx

theorem pieces_back (h : Layers A B L M) (j : I) :
    Faces (pieces M) (pieces L) j (A j).symm := by
  intro s hj
  have hh : pieces M s ≤ (pieces L s).comap (A j).symm.toLinearMap :=
    pieces_le fun i hi _ hx => le_pieces hi ((h i j (fun e => hj (e.symm ▸ hi))).2.1 _ hx)
  exact fun _ hx => hh hx

def standard (h : Layers A B L M) (j : I) : Cube I V ≃ₗ[k] Cube I V :=
  extendArrow (pieces_mono L) (pieces_mono M) (pieces_go h j) (pieces_back h j)

theorem standard_compat (h : Layers A B L M) (j : I) (x : V) :
    standard h j (chart (pieces L) x) = chart (pieces M) (A j x) :=
  shift_chart (pieces_mono L) (pieces_mono M) (pieces_go h j) x

def delta (A B : I → V ≃ₗ[k] V) (j : I) : Cube I V →ₗ[k] V :=
  ((B j).toLinearMap - (A j).toLinearMap).comp (LinearMap.proj {j}ᶜ)

theorem delta_chart (h : Layers A B L M) (j : I) (x : V) :
    delta A B j (chart (pieces L) x) = B j x - A j x := by
  let d := (B j).toLinearMap - (A j).toLinearMap
  have hh : pieces L {j}ᶜ ≤ LinearMap.ker d := by
    refine pieces_le fun i hi y hy => ?_
    have hj : i ≠ j := hi
    exact sub_eq_zero.mpr ((h i j hj.symm).2.2.1 y hy)
  have he := hh (cut_defect (pieces L {j}ᶜ) x)
  rw [LinearMap.mem_ker, map_sub,sub_eq_zero] at he
  exact he.symm

def lifted (h : Layers A B L M) (j : I) : Cube I V ≃ₗ[k] Cube I V :=
  perturb (standard_compat h j) (delta_chart h j)

theorem lifted_neutral (h : Layers A B L M) {j i : I} (e : j ≠ i) :
    Neutral (limits k i V) (standard h j) (lifted h j) := by
  apply neutral_perturb (standard_compat h j) (delta_chart h j)
  · intro _ hw
    exact shift_limits (p := pieces L) (q := pieces M) (a := A j) e hw
  · intro _ hw
    exact shift_limits (p := pieces M) (q := pieces L) (a := (A j).symm) e hw
  · intro w hw
    change ((B j).toLinearMap - (A j).toLinearMap) (w {j}ᶜ) = 0
    rw [hw {j}ᶜ (show i ≠ j from e.symm),map_zero]
  · intro w s hi
    exact cut_kill (le_pieces (L := M) hi ((h i j e).2.2.2 (w {j}ᶜ)))

#print axioms pieces_le
#print axioms le_pieces
#print axioms pieces_mono
#print axioms pieces_go
#print axioms pieces_back
#print axioms standard_compat
#print axioms delta_chart
#print axioms lifted_neutral

end WeightProof.Recognizable
