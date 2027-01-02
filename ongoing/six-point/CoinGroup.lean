import CoinPair
import CoinIntegral

/-!
A homogeneous primitive for the difference between doubling and its scalar.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.LinearBar

variable {M N G H : Type} [CommMonoid M] [CommMonoid N] [CommGroup G] [CommGroup H]
    {p q d j : ℕ}


def twice (M : Type) [CommMonoid M] : M →* M := (MonoidHom.id M) * (MonoidHom.id M)

def restrictForm (p : ℕ) (g : Form G) (K : List G) : ℚ :=
  if K.length = p then g (Slat.N (atom K)) else 0

theorem form_fixed (p : ℕ) (g : Form G) (a : G) (K : List G) :
    restrictForm p g (times a K) = restrictForm p g K := by
  have he : times a K = K.map (· * a) := by simp [times,mul_comm a]
  rw [restrictForm,restrictForm,he,List.length_map,atom_map,N_send]

theorem restricted_faces (g : Form G) {K : List G} (hk : K.length = p+1) :
    faces (restrictForm p g) K = g (bd (atom K)) := by
  rw [bd_eq, atom_raw]
  let T := g.comp Slat.N
  refine Eq.trans ?_ (faces_map T.toAddMonoidHom atom K).symm
  exact faces_congr fun J _ hj => by rw [restrictForm,ite_eq_left (by omega)];rfl

theorem scale_pair {f : List G → ℚ} (h : f [] = 0)
    (hi : ∀ a K, f (times a K) = f K) (hc : faces f = 0)
    (x : Chain G) (hx : x ∈ Cycle G p) :
    lin f (push (twice G) x) - (2:ℚ)^p * lin f x = 0 := by
  have hg : Global (lin f) :=
    lin_global fun a K => by simpa [times,mul_comm a] using hi a K
  have hb : push (twice G) x - (2:ℚ)^p • x ∈ Boundary G p :=
    Grid.square_scales G p x hx
  obtain ⟨y,_,he⟩ := hb
  change _ - (2:ℚ)^p • lin f x = 0
  rw [← map_smul,← map_sub,← he,bd_eq,global_N hg,lin_closed h hc]

theorem scale_group {f : List G → ℚ} (hs : Strict f (p+1))
    (hi : ∀ a K, f (times a K) = f K) (hc : faces f = 0) :
    ∃ b : List G → ℚ, Strict b p ∧ (∀ a K, b (times a K) = b K) ∧
        ∀ K, faces b K = f (K.map (twice G)) - (2:ℚ)^p * f K := by
  have hz : f [] = 0 := hs _ (by simp)
  let t : Form G := (lin f).comp (push (twice G)) - (2:ℚ)^p • lin f
  obtain ⟨g,hg⟩ := form_solve (f := t) (scale_pair (p := p) hz hi hc)
  have he : Global (lin f) :=
    lin_global fun a K => by simpa [times,mul_comm a] using hi a K
  refine ⟨restrictForm p g,fun K hk => ite_eq_right hk,form_fixed _ _,fun K => ?_⟩
  by_cases hk : K.length = p+1
  · have H := hg _ (N_graded (atom_degree hk))
    rw [bd_N] at H
    rw [restricted_faces g hk,H]
    change lin f (push (twice G) (Slat.N (atom K))) - (2:ℚ)^p * lin f (Slat.N (atom K)) = _
    rw [← N_push,global_N he,global_N he]
    change lin f (send (twice G) (atom K)) - (2:ℚ)^p * lin f (atom K) = _
    rw [← atom_map,lin_atom f hz,lin_atom f hz]
  rw [hs K hk,hs _ (by simpa using hk),mul_zero,sub_zero]
  exact faces_zero fun J _ hj => ite_eq_right (by omega)

#print axioms form_fixed
#print axioms restricted_faces
#print axioms scale_pair
#print axioms scale_group

end WeightProof.LinearBar
