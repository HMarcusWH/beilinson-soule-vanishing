import PassQuotient

/-!
A change by a homomorphism into the kernel splits additively on primitive input.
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

structure Cocycle (d : ℕ) (u : Form H) : Prop where
  fixed : Global u
  closed : Closed d u

def bill {u : Form H} (hu : Cocycle d u) : Hom H d →ₗ[ℚ] ℚ :=
  (Reln H d).liftQ (u.comp (Cycle H d).subtype) (by
    intro x hx
    exact global_boundary hu.fixed hu.closed hx)

theorem bill_cl {u : Form H} (hu : Cocycle d u) (x : Cycle H d) :
    bill hu (cl d x) = u x.val := rfl

theorem bill_fwd {u : Form P} (hu : Cocycle d u) (r : H →* P) (x : Cycle H d) :
    bill hu (fwd d r (cl d x)) = u (push r x.val) := rfl

theorem co_res (he : Residue π d ℓ f w) : Cocycle (d+1) w := ⟨he.basic,he.closed⟩

def gap (f : Form G) (r s : H →* G) : Form H := f.comp (push r) - f.comp (push s)

theorem gap_eq (f : Form G) (r s : H →* G) (x : Chain H) :
    gap f r s x = f (push r x) - f (push s x) := rfl

theorem gap_closed (he : Residue π d ℓ f w) {r s : H →* G} (hr : π.comp r = π.comp s) :
    Cocycle d (gap f r s) := by
  constructor
  · intro a x
    rw [gap_eq,gap_eq,push_shift,push_shift,he.top,he.top]
  intro y hy
  rw [gap_eq,← raw_push,← raw_push,← he.edge (push r y) (send_degree _ hy),
    ← he.edge (push s y) (send_degree _ hy),push_push,push_push,hr,sub_self]

theorem trivial_value (hd : 0 < d) (he : Residue π d ℓ f w) (x : Cycle H d) :
    f (push (1 : H →* G) x.val) = 0 := by
  have hw := he.onKernel (pushCycle d (1 : H →* π.ker) x)
  rw [← fwd_cl,fwd_one hd,LinearMap.zero_apply,map_zero,coe_pushCycle,push_push] at hw
  exact hw

theorem split_bill (hd : 0 < d) (he : Residue π d ℓ f w)
    (r s : H →* G) (i : H →* π.ker) (m : H × H →* G)
    (hl : ∀ a b, m (a,b) = s a * (i b).val) (hr : ∀ a, r a = m (a,a))
    (x : Cycle H d) (hx : cl d x ∈ Prim H d) :
    f (push r x.val) - f (push s x.val) = ℓ (fwd d i (cl d x)) := by
  let k := s.comp (MonoidHom.fst H H)
  have heq : π.comp m = π.comp k := by
    refine MonoidHom.ext ?_
    rintro ⟨a,b⟩
    change π (m _) = π (s a)
    rw [hl,map_mul,show π (i b).val = 1 from (i b).prop,mul_one]
  let L := bill (gap_closed he heq)
  have hv := congrArg L (mem_prim.mp hx)
  rw [map_sub,map_sub,map_zero] at hv
  change gap f m k (push (diag H) x.val) - gap f m k (push (MonoidHom.inl H H) x.val) -
    gap f m k (push (MonoidHom.inr H H) x.val) = 0 at hv
  simp only [gap_eq,push_push] at hv
  have h1 : m.comp (diag H) = r := MonoidHom.ext (fun a => (hr a).symm)
  have h2 : m.comp (MonoidHom.inl H H) = s := by
    refine MonoidHom.ext fun a => ?_
    change m (a,1) = _
    rw [hl,map_one,Subgroup.coe_one,mul_one]
  have h3 : m.comp (MonoidHom.inr H H) = π.ker.subtype.comp i := by
    refine MonoidHom.ext fun a => ?_
    change m (1,a) = _
    rw [hl,map_one,one_mul]
    rfl
  have h4 : k.comp (MonoidHom.inr H H) = 1 := MonoidHom.ext (fun _ => map_one s)
  rw [h1,h2,h3,h4,trivial_value hd he x,sub_zero,
    show k.comp (diag H) = s from rfl,show k.comp (MonoidHom.inl H H) = s from rfl,
    sub_self,sub_zero,sub_eq_zero] at hv
  rw [hv,← push_push]
  exact he.onKernel (pushCycle d i x)

#print axioms bill_cl
#print axioms bill_fwd
#print axioms co_res
#print axioms gap_eq
#print axioms gap_closed
#print axioms trivial_value
#print axioms split_bill

end WeightProof.Pass
