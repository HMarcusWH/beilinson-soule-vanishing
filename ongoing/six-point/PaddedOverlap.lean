import ImageRange
import WitnessTransfer

/-!
The split test at arbitrary exterior rank. Injectivity of padding preserves
the common image and the kernel. The input rank need not equal the degree.
-/
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open PolyRep SixPoint.Elimination
open scoped Classical

namespace WeightProof.PaddedOverlap

open WitnessTransfer
variable {F : Type} [Field F] {w d r n M : ℕ} {u : r ≤ n} {v : wedgeRank r ≤ n}
    {z : Chain (SquareGL F r)} {a : Chain (SquareGL F r × SquareGL F r)}
    {b : Chain (SquareGL F n)}

def Split {G H : Type} [Group G] [Group H] (L J : G →* H) (d M : ℕ) (b : Chain H) : Prop :=
  Overlap.Represented L d M b ∨
    ∃ t, Overlap.Represented J d M t ∧ ∀ g ∈ labels (bd (b - t)), g ∈ L.range

theorem padded {G H : Type} [Group G] [Group H] {L J : G →* H} {x : Chain H}
    (h : Overlap.Represented J d M x) : Split L J d M x := by
  refine .inr ⟨x,h,?_⟩
  simp [labels]

theorem fill [IsAlgClosed F] (hr : 7 ≤ r) (hd : 2 ≤ d) (hc : (r : ℤ) - 2^w ≠ 0)
    (ht : AtRank d u v w z a b)
    (h : Split (liftWedge F v) (SquareGL.pad F u) d M b) :
    z ∈ Boundary _ d := by
  let j := Growth.rank_le (d := r) (by omega)
  have he : (SquareGL.pad F v).comp (SquareGL.pad F j) = SquareGL.pad F u :=
    SquareGL.pad_comp_pad j v
  have inj := Scalar.pad_injective F v
  let m := M + z.support.card + a.support.card
  have bigger {f : SquareGL F r →* SquareGL F n} {x : Chain (SquareGL F n)}
      (h : Overlap.Represented f d M x) : Overlap.Represented f d m x := by
    obtain ⟨t,ht,et,hs,hh⟩ := h
    exact ⟨t,ht,et,by unfold m; omega,hh⟩
  have hz : z.support.card ≤ m := by unfold m; omega
  have ha : a.support.card ≤ m := by unfold m; omega
  rcases h with h | ⟨t,ht',hg⟩
  · obtain ⟨p,hp⟩ := WedgeOverlap.lifts hr j
    obtain ⟨hu,hi,ho⟩ := hp F
    have hL : Function.Injective ((liftWedge F v).comp (Torus.line F {p})) :=
      inj.comp hi
    have hov (g) (hg : liftWedge F v g ∈ (SquareGL.pad F u).range) :
        liftWedge F v g ∈ ((liftWedge F v).comp (Torus.line F {p})).range := by
      rw [← he] at hg
      obtain ⟨x,hx⟩ := hg
      obtain ⟨y,hy⟩ := ho g ⟨x, inj hx⟩
      exact ⟨y, congrArg (SquareGL.pad F v) hy⟩
    have hk : (liftWedge F v).ker = ((wedge r).gl F).ker := by
      ext x
      simp only [MonoidHom.mem_ker, liftWedge, MonoidHom.comp_apply]
      exact ⟨fun h => inj (h.trans (map_one _).symm), fun h => by rw [h, map_one]⟩
    obtain ⟨fin,hsize⟩ := WedgeKernel.small F r (by omega)
    have hsize' : ∃ _ : Fintype (liftWedge F v).ker,
        Fintype.card (liftWedge F v).ker ≤ 2 := by rw [hk]; exact ⟨fin,hsize⟩
    obtain ⟨fin',hk'⟩ := hsize'
    obtain ⟨B,hB⟩ := DualOverlap.uniform d m 2 hd
    obtain ⟨y,hy,ey,_⟩ := hB _ _ _ _ _ _ _ _ hu hL hov hk' _ _ _ _ ht hz ha (bigger h)
    exact ⟨y,hy,ey⟩
  · obtain ⟨S,hS,hsub⟩ := WedgeOverlap.contained hr j
    obtain ⟨hi,hu,fin,hk⟩ := Torus.properties F S hS
    have hov (g) (hg : SquareGL.pad F u g ∈ (liftWedge F v).range) :
        g ∈ (Torus.line F S).range := by
      rw [← he] at hg
      obtain ⟨x,hx⟩ := hg
      exact hsub F g ⟨x,inj hx⟩
    obtain ⟨B,hB⟩ := Overlap.mixed d m r hd
    obtain ⟨y,hy,ey,_⟩ := hB _ _ _ _ _ _ _ _ (Scalar.pad_injective F u) hi hov hu hk _
      hc _ _ _ ht hz ha _ (bigger ht') hg
    exact ⟨y,hy,ey⟩

#print axioms padded
#print axioms fill

end WeightProof.PaddedOverlap
