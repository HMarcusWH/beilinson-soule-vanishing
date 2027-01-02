import PlaneOrbits

/-!
Lift the three-mark defect through a retraction and subtract one third at every oriented face. The correction has zero vertical differential.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open WeightProof.Shear

variable {B : Design G V} {h g : Row G V} {L : List V} {f : Form G}
  {K U : Subgroup G} {x : Chain G} {a b : V} {u : G}

variable {D T : Subgroup G} {τ : G →* G} {c : V}
variable {φ : G →* G} {r : Form G} {J : List V}

def Turns (B : Design G V) (L : List V) := ∀ J, J.Perm L → ∃ t, move B t L = J

theorem third_lift (hb : Base B 2 [a,b]) (hs : Turns B [a,b,c])
    (ht : Retracts (fixers B [a,b,c]) (fixers B [a,b]))
    (hn : Natural B h) (hc : Closed d (h [a,b,c])) :
    ∃ v : Row G V, Natural B v ∧ (∀ L, Full B 2 L → Closed d (v L)) ∧
      ∀ (I : List V) (w : V), (I ++ [w]).Perm [a,b,c] →
        ∀ x ∈ Degree G d, raw x ∈ rel (fixers B [a,b,c] : Set G) → v I x = h (I ++ [w]) x := by
  obtain ⟨r,hr,he,ha⟩ := lift_retract ht (natural_fixed hn _) hc
  refine ⟨_,spread_natural hr,fun L hL => closed_on_orbit hb hr he hL,?_⟩
  intro I w hp x hx hz
  obtain ⟨t,hm⟩ := hs _ hp
  have hm' : move B t [a,b] = I := by
    have hh : move B t [a,b] ++ [B.act t c] = I ++ [w] := hm
    simpa using congrArg List.dropLast hh
  have hz' : raw x ∈ rel (fixers B (I ++ [w]) : Set G) := by rwa [fixers_perm B hp]
  rw [natural_move (spread_natural hr) hm',natural_move hn hm]
  have hv := spread_at hr 1 (shift t⁻¹ x)
  rw [move_one,shift_one] at hv
  exact hv.trans (ha _ (send_degree _ hx) (relative_move hm hz'))

def third (h v : Row G V) : Row G V := fun L => h L - (1/3 : ℚ) • v L

theorem third_natural (hh : Natural B h) (hg : Natural B g) : Natural B (third h g) := by
  intro u K z
  simp only [third,LinearMap.sub_apply,LinearMap.smul_apply,hh u K z,hg u K z]

theorem third_integrates {v : Row G V} (he : Integrates B 2 (d+1) h g)
    (hc : ∀ L, Full B 2 L → Closed d (v L)) : Integrates B 2 (d+1) h (third g v) := by
  intro K hK y hy
  rw [third,LinearMap.sub_apply,he _ hK _ hy,LinearMap.smul_apply,hc _ hK _ hy,smul_zero,sub_zero]

omit [Group G] in
theorem third_mean (hh : Signed h) (I : List V) (w : V) (hi : I.length = 2)
    (he : ∀ K, K.Perm I → g K x = faces h (K ++ [w]) x) :
    signMean 2 (third h g) I x = h I x - (1/3 : ℚ) • faces h (I ++ [w]) x := by
  let t (K : List V) := h K x - (1/3 : ℚ) • faces h (K ++ [w]) x
  rw [mean_at]
  refine signMean_value 2 (h := t) hi ?_ ?_
  · intro R i j L
    simp only [t,hh R i j L,List.append_assoc,List.cons_append,
      signed_faces hh R i j (L ++ [w]),LinearMap.neg_apply,smul_neg]
    abel
  intro K hp
  simp only [third,t,LinearMap.sub_apply,LinearMap.smul_apply,he _ hp]

theorem third_kills (hh : Signed h)
    (he : ∀ (I : List V) (w : V), (I ++ [w]).Perm [a,b,c] →
        ∀ x ∈ Degree G d, raw x ∈ rel (fixers B [a,b,c] : Set G) → g I x = faces h (I ++ [w]) x) :
    Kills (fixers B [a,b,c]) d (faces (signMean 2 (third h g)) [a,b,c]) := by
  intro x hx hr
  have hw (i j k : V) (hp : [i,j,k].Perm [a,b,c]) :
      signMean 2 (third h g) [i,j] x = h [i,j] x - (1/3 : ℚ) • faces h [i,j,k] x :=
    third_mean hh [i,j] k rfl fun K hK => he K k ((hK.append_right _).trans hp) x hx hr
  have hp : [a,c,b].Perm [a,b,c] := (List.Perm.swap b c []).cons _
  have hq : [b,c,a].Perm [a,b,c] :=
    ((List.Perm.swap a c []).cons b).trans (List.Perm.swap a b [c])
  have ht := signed_faces hh
  have hab : faces h [b,a,c] = -faces h [a,b,c] := ht [] a b _
  have hac : faces h [a,c,b] = -faces h [a,b,c] := ht [a] b c []
  have hbc : faces h [b,c,a] = -faces h [b,a,c] := ht [b] a c []
  rw [show faces (signMean 2 (third h g)) [a,b,c] =
    signMean 2 (third h g) [b,c] - (signMean 2 (third h g) [a,c] -
      signMean 2 (third h g) [a,b]) by simp [faces]]
  simp only [LinearMap.sub_apply,hw a b c (List.Perm.refl _),hw a c b hp,hw b c a hq,
    hbc,hac,hab,LinearMap.neg_apply,smul_eq_mul]
  simp only [faces,LinearMap.sub_apply,LinearMap.zero_apply]
  ring

theorem fix_triangle (ho : Ordered B) (hb : Base B 2 [a,b]) (hs : Turns B [a,b,c])
    (ht : Retracts (fixers B [a,b,c]) (fixers B [a,b])) (hl : Full B 3 [a,b,c])
    (ha : Ladder B f 1 (d+1) h) (hn : Natural B g) (hh : Signed g)
    (he : Integrates B 2 (d+1) (faces h) g) :
    ∃ v, Ladder B f 2 d v ∧ Kills (fixers B [a,b,c]) d (faces v [a,b,c]) := by
  have hw : Ladder B f 2 d g := .next ha hn hh he
  obtain ⟨v,hv,hv',hv''⟩ := third_lift hb hs ht (natural_faces hn) (ladder_closed hw hl)
  exact ⟨_,.next ha (mean_natural _ (third_natural hn hv)) (signed_mean _ _)
    (mean_integrates ho (signed_faces (ladder_signed ha)) (third_integrates he hv')),
    third_kills hh hv''⟩

#print axioms third_lift
#print axioms third_natural
#print axioms third_integrates
#print axioms third_mean
#print axioms third_kills
#print axioms fix_triangle

end WeightProof.Frame
