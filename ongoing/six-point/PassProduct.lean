import PassRead

/-!
The discrepancy is read on a product of an arbitrary loop and a primitive class.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pass

variable {G P H J : Type} [Group G] [Group P] [Group H] [Group J]
    {π : G →* P} {d p q : ℕ}


variable {h g u c : Box G P} {b : Box P P}


variable {D : Copies π} {i j n : ℕ} {A : Set (Box G P)}

variable {ℓ : Hom π.ker d →ₗ[ℚ] ℚ}
variable {f : Form G} {w : Form P}

open WeightProof.Grid


structure Trace (π : G →* P) (φ : J × H →* P) (a : J)
    (i : H →* π.ker) : Prop where
  data : ∃ (r s : H →* G) (T : G) (m : H × H →* G),
    Window π φ a r s T ∧ (∀ b c, m (b,c) = s b * (i c).val) ∧ (∀ b, r b = m (b,b))

theorem read (hs : Function.Surjective π) (he : Residue π d ℓ f w)
    {φ : J × H →* P} {a : J} {i : H →* π.ker}
    (ht : Trace π φ a i) (ha : a ≠ 1) (hd : 0 < d) (x : Prim H d) :
    bill (co_res he) (fwd (d+1) φ (cross (show 1+d=d+1 by omega) (loop a) x.val)) =
      -ℓ (fwd d i x.val) := by
  obtain ⟨r,s,T,m,hr,h1,h2⟩ := ht.data
  obtain ⟨z,hz⟩ := cl_surj d x.val
  have hw := split_bill hd he r s i m h1 h2 z (by rw [hz];exact x.prop)
  rw [← hz,window_read hs he hr ha z,← hw,neg_sub]

theorem trace_of_commute {φ : J × H →* P} {a : J} {i : H →* π.ker}
    {r s : H →* G} {T : G} (hr : Window π φ a r s T)
    (h1 : ∀ b c, Commute (s b) (i c).val)
    (h2 : ∀ b, r b = s b * (i b).val) : Trace π φ a i := by
  let m : H × H →* G :=
    { toFun := fun p => s p.1 * (i p.2).val
      map_one' := by simp
      map_mul' := by
        intro a b
        simp only [Prod.fst_mul,Prod.snd_mul,map_mul,Subgroup.coe_mul,mul_assoc]
        rw [← mul_assoc (s b.1),(h1 _ _).eq,mul_assoc] }
  exact ⟨⟨r,s,T,m,hr,fun _ _ => rfl,h2⟩⟩

#print axioms read
#print axioms trace_of_commute

end WeightProof.Pass
