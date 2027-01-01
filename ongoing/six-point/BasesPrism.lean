import BasesCorrection

/-!
The prism between independent vertex averaging and the identity on homogeneous tuples.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Bases

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


variable {S : Subgroup G} [Fintype S] {h g : List G → ℚ}

def bridge (S : Subgroup G) [Fintype S] (f : List G → ℚ) : List G → ℚ
  | [] => 0
  | a::K => mix S (fun J => f (a::J)) (a::K) - bridge S (fun J => f (a::J)) K

theorem bridge_sub (S : Subgroup G) [Fintype S] (f g : List G → ℚ) (K : List G) :
    bridge S (fun L => f L - g L) K = bridge S f K - bridge S g K := by
  induction K generalizing f g with
  | nil => simp [bridge]
  | cons a K ih =>
    rw [bridge,bridge,bridge,mix_sub,ih]
    abel

theorem prism (S : Subgroup G) [Fintype S] (f : List G → ℚ) (K : List G) :
    faces (bridge S f) K + bridge S (faces f) K = mix S f K - f K := by
  induction K generalizing f with
  | nil => simp [faces,bridge,mix]
  | cons a K ih =>
    let g (L : List G) := f (a::L)
    have h1 : (fun L => faces f (a::L)) = fun L => f L - faces g L := rfl
    have h2 : (fun L => bridge S f (a::L)) =
        fun L => mix S g (a::L) - bridge S g L := rfl
    rw [faces,bridge,h1,h2,faces_sub,mix_sub,bridge_sub,mix_faces,faces]
    have he := ih g
    change _ = mix S f (a::K) - g K
    rw [show g K = mix S g K - (faces (bridge S g) K + bridge S (faces g) K) from
      (by rw [he]; abel)]
    abel

theorem bridge_map (S : Subgroup G) [Fintype S] (f : List G → ℚ) (K : List G) (a : G) :
    bridge S f (K.map (· * a)) = bridge S (fun L => f (L.map (· * a))) K := by
  induction K generalizing f with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons,bridge,bridge,ih]
    have he := mix_map S (fun T => f (x*a::T)) (x::L) a
    rw [List.map_cons] at he
    rw [he];rfl

theorem bridge_closed (S : Subgroup G) [Fintype S] (hc : faces h = 0) :
    faces (bridge S h) = mix S h - h := by
  have he (K : List G) : bridge S 0 K = 0 :=
    by
      have hs := bridge_sub S 0 0 K
      rw [sub_self,show (fun L : List G => (0 : List G → ℚ) L - (0 : List G → ℚ) L) = 0 from sub_self _] at hs
      exact hs
  ext K
  have hp := prism S h K
  rw [hc,he,add_zero] at hp
  exact hp

#print axioms bridge_sub
#print axioms prism
#print axioms bridge_map
#print axioms bridge_closed

end WeightProof.Bases
