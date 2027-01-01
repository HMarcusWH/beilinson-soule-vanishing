import CoinMarks
import FrameSurjection

/-!
Interchange between nonempty lists and homogeneous chains. Empty lists evaluate to zero.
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


variable {X Y : Type}

def points : Slat X → List X
  | .tip x => [x]
  | .add x s => x::points s

def atom : List X → Chain X
  | [] => 0
  | [x] => one (tip x)
  | x::y::L => cone x (atom (y::L))

theorem points_map (u : X → Y) (s : Slat X) :
    points (s.map u) = (points s).map u := by
  induction s <;> simp [points,Slat.map, *]

theorem points_size (s : Slat X) : (points s).length = s.len + 1 := by
  induction s <;> simp [points,len, *]

theorem as_atom (x : X) (K : List X) : ∃ s, points s = x::K := by
  induction K generalizing x with
  | nil => exact ⟨tip x,rfl⟩
  | cons y L ih =>
    obtain ⟨s,hs⟩ := ih y
    exact ⟨add x s,by rw [points,hs]⟩

theorem atom_points (s : Slat X) : atom (points s) = one s := by
  induction s with
  | tip => rfl
  | add x s ih =>
    have he : atom (x::points s) = cone x (atom (points s)) := by cases s <;> rfl
    rw [points,he,ih,cone_one]

theorem atom_map (u : X → Y) (L : List X) : atom (L.map u) = send u (atom L) := by
  cases L with
  | nil => exact (map_zero _).symm
  | cons x L =>
    obtain ⟨s,hs⟩ := as_atom x L
    rw [← hs,← points_map,atom_points,atom_points,send_one]

theorem atom_degree {K : List X} (hk : K.length = d+1) : atom K ∈ Degree X d := by
  cases K with
  | nil => simp at hk
  | cons x K =>
    obtain ⟨s,hs⟩ := as_atom x K
    rw [← hs,points_size] at hk
    rw [← hs,atom_points]
    exact Finsupp.single_mem_supported _ _ (Nat.succ.inj hk)

theorem atom_raw (K : List X) : raw (atom K) = faces atom K := by
  induction K with
  | nil => exact map_zero _
  | cons x K ih =>
    rw [faces]
    cases K with
    | nil => simp [atom,faces,raw_one,bord]
    | cons y L =>
      rw [atom,raw_cone,ih]
      cases L with
      | nil => simp [atom,faces,ε_one,aug]
      | cons z L =>
        have hz : ε (atom (y::z::L)) = 0 := by
          obtain ⟨s,hs⟩ := as_atom z L
          rw [← hs,← points,atom_points,ε_one]
          simp [aug]
        rw [hz,zero_smul,sub_zero]
        have hf : cone x (faces atom (y::z::L)) =
            faces (fun J => cone x (atom J)) (y::z::L) :=
          faces_map (cone x).toAddMonoidHom atom _
        rw [hf]
        apply congrArg (atom (y::z::L) - ·)
        apply faces_congr
        intro J _ hj
        cases J with
        | nil => simp at hj
        | cons => rfl

#print axioms points_map
#print axioms points_size
#print axioms as_atom
#print axioms atom_points
#print axioms atom_map
#print axioms atom_degree
#print axioms atom_raw

end WeightProof.LinearBar
