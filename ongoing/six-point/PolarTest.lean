import PolarLeibniz
import AnchorVirtual

/-!
Linear tests in the weight quotient. A test may first remove any
subspace. This retains the direction of the original class.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Polar

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


open WeightProof.Anchor

variable {w : ℕ} {S : Submodule ℚ (Weight F d w)} {x : Chain G}

def testSpace (S : Submodule ℚ (Weight F d w)) (n : ℕ) :=
  Grid.chainSpace (S.comap (detect w (MonoidHom.id (Single F n))))

theorem test_boundary (S : Submodule ℚ (Weight F d w)) (n : ℕ) :
    Boundary (Single F n) d ≤ testSpace S n := Grid.chain_boundary _

theorem test_class {x : Chain (Single F n)} (hx : x ∈ Cycle _ d) :
    x ∈ testSpace S n ↔ detect w (MonoidHom.id _) (cl d ⟨x,hx⟩) ∈ S :=
  Grid.chain_iff hx

theorem test_push (f : G →* Single F n) (hx : x ∈ Cycle _ d) :
    push f x ∈ testSpace S n ↔ detect w f (cl d ⟨x,hx⟩) ∈ S := by
  rw [test_class (push_cycle f hx)]
  have he : cl d ⟨push f x,push_cycle f hx⟩ = fwd d f (cl d ⟨x,hx⟩) :=
    (fwd_cl d f ⟨x,hx⟩).symm
  rw [he,detect_comp,MonoidHom.id_comp]

theorem test_pad (u : n ≤ m) {x : Chain (Single F n)} (hx : x ∈ Cycle _ d) :
    push (SquareGL.pad F u) x ∈ testSpace S m ↔ x ∈ testSpace S n := by
  rw [test_push _ hx,test_class hx]
  have hh := detect_pad (q := w) (d := d) u (MonoidHom.id (Single F n))
  rw [MonoidHom.comp_id] at hh
  rw [hh]

theorem test_primitive (hd : 0 < d) {x : Chain (Single F n)} (hx : x ∈ Primitive _ d) :
    x ∈ testSpace S n ↔ pick F d w (ι n (pcl d ⟨x,hx⟩)) ∈ S := by
  rw [test_class hx.1,detect_apply,show cl d ⟨x,hx.1⟩ = (pcl d ⟨x,hx⟩).val from rfl,
    symbol_primitive hd,Integral.value_id]

theorem detected_cover {K : Subgroup (Single F n)} (h : Detected (testSpace S n) K d m)
    (L : Subgroup K) [L.FiniteIndex] :
    ∃ (t : Chain L) (ht : t ∈ Cycle L d),
      detect w (K.subtype.comp L.subtype) (cl d ⟨t,ht⟩) ∉ S ∧
      t.support.card ≤ Nat.card (K ⧸ L) * m := by
  obtain ⟨t,ht,hn,hc⟩ := detect_cover (test_boundary S n) h L
  exact ⟨t,ht,fun h => hn ((test_push _ ht).mpr h),hc⟩

theorem detected_rank (hd : 0 < d) (hs : NoSplit F d w)
    {K : Subgroup (Single F n)} (h : Detected (testSpace S n) K d m) : w ≤ n := by
  obtain ⟨x,hx,hn,_⟩ := h
  by_contra! h
  exact hn ((test_push _ hx).mpr (by rw [low_rank hd hs h];exact S.zero_mem))

#print axioms test_boundary
#print axioms test_class
#print axioms test_push
#print axioms test_pad
#print axioms test_primitive
#print axioms detected_cover
#print axioms detected_rank

end WeightProof.Polar
