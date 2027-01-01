import PlaneIntersection
import RayRepeat

/-!
A configuration cocycle on the projective plane vanishes on three collinear points with two exterior points, including permutations and repetitions.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Plane

open WeightProof.Frame WeightProof.Rays WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 3} {d q : ℕ}

variable {A C X Y Z : Mark F} {L J : List (Mark F)} {g t : Single F 3}

variable {B : Mark F} {s : List (Mark F) → ℚ}

omit [Field F] in
theorem sample_perm (hs : Signed s) (hp : L.Perm J) (he : s J = 0) : s L = 0 := by
  have hh := signed_or hs [] hp
  rw [List.nil_append,List.nil_append,he,neg_zero] at hh
  exact hh.elim id id

theorem sample_exterior (hs : Config (space F) 4 s) (ha : Point A) (hb : Point B)
    (hc : Point C) (hx : Point X) (hy : Point Y) (ha' : On A) (hb' : On B)
    (hc' : On C) (hx' : ¬ On X) (hy' : ¬ On Y) :
    s [A,B,C,X,Y] = 0 := by
  by_cases hn : [A,B,C,X,Y].Nodup
  · have hh : Admissible [A,B,C,X,Y] := by
      refine ⟨hn,?_⟩
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨ha,hb,hc,hx,hy⟩
    obtain ⟨u,hu,hu',he⟩ := outside_swap hx hy hx' hy'
    have hm := hs.inv _ (show Full (space F) 5 [A,B,C,X,Y] from ⟨hh,rfl⟩) u
    change s [turn u A,turn u B,turn u C,turn u X,turn u Y] = _ at hm
    rw [he _ ha ha',he _ hb hb',he _ hc hc',hu,hu'] at hm
    have hh' : s [A,B,C,Y,X] = -s [A,B,C,X,Y] := hs.sign [A,B,C] X Y []
    linarith
  exact signed_nodup hs.sign _ hn

theorem projected_exterior (hs : Config (space F) 4 s)
    (ha : Point A) (hb : Point B) (hc : Point C) (hx : Point X) (hy : Point Y)
    (ha' : On (turn g A)) (hb' : On (turn g B)) (hc' : On (turn g C))
    (hx' : ¬ On (turn g X)) (hy' : ¬ On (turn g Y)) :
    s [A,B,C,X,Y] = 0 := by
  by_cases hn : [A,B,C,X,Y].Nodup
  · have hh : Admissible [A,B,C,X,Y] := by
      refine ⟨hn,?_⟩
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨ha,hb,hc,hx,hy⟩
    rw [← hs.inv _ (show Full (space F) 5 [A,B,C,X,Y] from ⟨hh,rfl⟩) g]
    exact sample_exterior hs (turn_point _ ha) (turn_point _ hb) (turn_point _ hc)
      (turn_point _ hx) (turn_point _ hy) ha' hb' hc' hx' hy'
  exact signed_nodup hs.sign _ hn

#print axioms sample_perm
#print axioms sample_exterior
#print axioms projected_exterior

end WeightProof.Plane
