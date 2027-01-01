import WedgeOverlap
import DualOverlap
import Gauge
import Restriction

/-!
Arbitrary support with a split exterior witness. There is no cost bound
on a discarded part whose boundary is carried by the exterior subgroup.
In the closed-field test the chosen part can be required to use only
original simplices, so the criterion does not posit a new filling.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open PolyRep SixPoint.Elimination
open scoped Classical

namespace WeightProof.ImageRange

open Growth

variable {d w m : ℕ} {u : d ≤ wedgeRank d}
    {F : Type} [Field F] {z : Chain (SquareGL F d)}
    {a : Chain (SquareGL F d × SquareGL F d)}
    {b : Chain (SquareGL F (wedgeRank d))}

/-- For nonzero exterior coefficient one may first discard a part
whose boundary uses only exterior labels. The cost m is measured on
representatives of the retained part before normalization. -/
def Split (u : d ≤ wedgeRank d) (w m : ℕ) (b : Chain (SquareGL F (wedgeRank d))) : Prop :=
  Overlap.Represented ((wedge d).gl F) d m b ∨
    ((d : ℤ) - 2^w ≠ 0 ∧ ∃ t, t.support ⊆ b.support ∧
      Overlap.Represented (SquareGL.pad F u) d m t ∧
      ∀ g ∈ labels (bd (b - t)), g ∈ ((wedge d).gl F).range)

private theorem full {G H : Type} [Group G] [Group H] {x : Chain H} {f : G →* H}
    (h : Overlap.Represented f d m x) {M : ℕ} (hm : m ≤ M) :
    Overlap.Represented f d M x := by
  obtain ⟨v, hv, e, k, hh⟩ := h
  exact ⟨v, hv, e, k.trans hm, hh⟩

theorem mono (h : Split u w m b) {M : ℕ} (hm : m ≤ M) : Split u w M b := by
  rcases h with h | ⟨ne,t,hs,hr,he⟩
  · exact .inl (full h hm)
  exact .inr ⟨ne, t, hs, full hr hm, he⟩

theorem padded (hc : (d : ℤ) - 2^w ≠ 0)
    (h : Overlap.Represented (SquareGL.pad F u) d m b) : Split u w m b := by
  refine .inr ⟨hc, b, Finset.Subset.refl _, h, ?_⟩
  simp [labels]

private theorem map_rep {G H G' H' : Type} [Group G] [Group H] [Group G'] [Group H']
    {x : Chain H} {f : G →* H} {g : G' →* H'} {p : G →* G'} {q : H →* H'}
    (h : Overlap.Represented f d m x) (eq : q.comp f = g.comp p) :
    Overlap.Represented g d m (push q x) := by
  obtain ⟨v, hv, e, k, hh⟩ := h
  refine ⟨push q v, send_degree _ hv, by rw [N_push, e],
    (AbelianGrowth.push_cost ..).trans k, ?_⟩
  intro t ht
  rw [raw_push] at ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (show t ∈ ((raw v).mapDomain (Slat.map q)).support from ht))
  obtain ⟨y, hy⟩ := hh _ hs
  refine ⟨p y, ?_⟩
  rw [head_map, ← hy]
  exact (DFunLike.congr_fun eq y).symm

private theorem labels_push {G H G' H' : Type} [Group G] [Group H] [Group G'] [Group H']
    {x : Chain H} {f : G →* H} {g : G' →* H'} {p : G →* G'} {q : H →* H'}
    (h : ∀ a ∈ labels x, a ∈ f.range) (eq : q.comp f = g.comp p) :
    ∀ a ∈ labels (push q x), a ∈ g.range := by
  intro a ha
  obtain ⟨s, hs, hsa⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (show s ∈ (x.mapDomain (Slat.map q)).support from hs))
  rw [SixPoint.Diagonal.entries_map] at hsa
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hsa
  obtain ⟨y, hy⟩ := h r (Finset.mem_biUnion.mpr ⟨t, ht, hr⟩)
  exact ⟨p y, by rw [← hy]; exact (DFunLike.congr_fun eq y).symm⟩

private theorem enlarge {G : Type} [Group G] {x : Chain G} {B C : ℕ}
    (h : Filled d B x) (e : B ≤ C) : Filled d C x := by
  obtain ⟨v, hv, he, hs⟩ := h
  exact ⟨v, hv, he, hs.trans e⟩

/-- A common bound at arbitrary support and any coefficient. The field
need only be algebraically closed on the output side. -/
theorem uniform (d m : ℕ) (hd : 7 ≤ d) (u : d ≤ wedgeRank d) :
    ∃ B, ∀ (F K : Type) [Field F] [Field K] [IsAlgClosed K] (f : F →+* K)
      (w : ℕ) z a b, Test u w z a b → z.support.card ≤ m → a.support.card ≤ m →
      Split u w m b → Filled d B (push (SquareGL.map f d) z) := by
  obtain ⟨B, hB⟩ := Overlap.mixed d m d (by omega)
  obtain ⟨C, hC⟩ := DualOverlap.uniform d m 2 (by omega)
  refine ⟨max B C, ?_⟩
  intro F K inst inst' ac f w z a b ht sz sa hs
  have hw := Restriction.push_test f ht
  have h1 := (AbelianGrowth.push_cost (SquareGL.map f d) z).trans sz
  have h2 := (AbelianGrowth.push_cost ((SquareGL.map f d).prodMap (SquareGL.map f d)) a).trans sa
  rcases hs with hl | ⟨hc, t, _, hj, hr⟩
  · obtain ⟨p, hp⟩ := WedgeOverlap.lifts hd u
    obtain ⟨hu, hi, ho⟩ := hp K
    obtain ⟨fin, hk⟩ := WedgeKernel.small K d (by omega)
    have hrep := map_rep hl (Change.representation f (wedge d))
    exact enlarge (hC _ _ _ _ _ _ _ _ hu hi ho hk _ _ _ _ hw h1 h2 hrep) (le_max_right ..)
  · obtain ⟨S, hS, hsub⟩ := WedgeOverlap.contained hd u
    obtain ⟨hi, hu, fin, hk⟩ := Torus.properties K S hS
    have hrep := map_rep hj (Change.padding f u)
    have hlabels := labels_push hr (Change.representation f (wedge d))
    rw [← bd_push, map_sub] at hlabels
    exact enlarge (hB _ _ _ _ _ _ _ _ (Scalar.pad_injective K u) hi (hsub K) hu hk _ hc
      _ _ _ hw h1 h2 _ hrep hlabels) (le_max_left ..)

theorem closed (d m : ℕ) (hd : 7 ≤ d) (u : d ≤ wedgeRank d) :
    ∃ B, ∀ (F : Type) [Field F] [IsAlgClosed F] (w : ℕ) (z : Chain (SquareGL F d)) a b,
      Test u w z a b → z.support.card ≤ m → a.support.card ≤ m →
      Split u w m b → Filled d B z := by
  obtain ⟨B, hB⟩ := uniform d m hd u
  refine ⟨B, fun F _ _ w z a b h sz sa hs => ?_⟩
  have hf := hB F F (RingHom.id _) w z a b h sz sa hs
  have e : SquareGL.map (RingHom.id F) d = MonoidHom.id _ :=
    MonoidHom.ext fun g => Units.ext (Matrix.ext fun _ _ => rfl)
  rwa [e, push_id] at hf

#print axioms mono
#print axioms padded
#print axioms uniform
#print axioms closed

end WeightProof.ImageRange
