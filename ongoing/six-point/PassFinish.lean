import PassSource

/-!
Transgression as a global form whose differential factors through the quotient.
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

def focus (π : G →* P) (h : Box G P) : Form G :=
  Finsupp.linearCombination ℚ (fun s : Slat G => h (one (tip (π s.head))) (one s))

theorem focus_global (he : EquivBox π h) : Global (focus π h) := by
  intro a x
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hi := he a (one (tip (π s.head))) (one s)
  rw [shift,send_one,shift,send_one,map] at hi
  rw [shift,send_one,focus,one,Finsupp.linearCombination_single,one_smul,head_map,map_mul]
  simp only [one,Finsupp.linearCombination_single,one_smul]
  exact congrArg (x s • ·) hi

def desc (b : Box P P) := inside (MonoidHom.id P) b (one (tip 1))

theorem focus_eq (ht : ∀ y ∈ Degree P 1, ∀ x ∈ Degree G d,
    h (raw y) x = b y (push π x)) {x : Chain G} (hx : x ∈ Degree G d) :
    focus π h x = h (one (tip 1)) x - desc b (push π x) := by
  have he := inside_rel ht _ (one_mem_degree (s := tip 1) rfl) x hx
  rw [raw_zero (one_mem_degree rfl),map_zero,LinearMap.zero_apply,sub_zero,
    ε_one,aug,Int.cast_one,one_smul] at he
  exact he.symm

def Extends (π : G →* P) (d : ℕ) (ℓ : Hom π.ker d →ₗ[ℚ] ℚ) (f : Form G) :=
  Global f ∧ (∀ x : Cycle π.ker d, f (push π.ker.subtype x.val) = ℓ (cl d x)) ∧
    ∀ x ∈ Degree G (d+1), push π x = 0 → f (raw x) = 0

theorem constant_normal (π : G →* P) (x : Chain π.ker) :
    N (push π (push π.ker.subtype x)) = push π (push π.ker.subtype x) := by
  rw [push_push,show π.comp π.ker.subtype = 1 from MonoidHom.ext (fun a => a.prop)]
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [push_one,N_one,core,head_map,MonoidHom.one_apply,inv_one,tag]
  simp [Slat.map_map,Function.comp_def]
  rfl

theorem extend (hu : Carries π d ℓ u) (hs : Solved π 1 d (u.comp raw)) :
    ∃ f : Form G, Extends π d ℓ f := by
  obtain ⟨c,b,hc,hb,he⟩ := hs
  let t := u - (c.flip.comp raw).flip
  have hn : EquivBox π t := sub hu.equiv (vco hc)
  have ht (y) (hy : y ∈ Degree P 1) (x) (hx : x ∈ Degree G d) :
      t (raw y) x = b y (push π x) := by
    change u (raw y) x - c (raw y) (raw x) = _
    have hz := he y hy x hx
    rw [LinearMap.comp_apply] at hz
    rw [hz,add_sub_cancel_left]
  let f := focus π t + ((desc b).comp N).comp (push π)
  refine ⟨f,?_,?_,?_⟩
  · intro a x
    simp only [f,LinearMap.add_apply,LinearMap.comp_apply,focus_global hn a,push_shift]
    rw [show N (shift (π a) (push π x)) = N (push π x) from N_send _ _]
  · intro x
    have hr := rel_incl _ x.prop
    unfold f
    rw [LinearMap.add_apply,LinearMap.comp_apply,
      LinearMap.comp_apply,constant_normal,focus_eq ht hr.1,sub_add_cancel]
    change u _ _ - c (one (tip 1)) (raw (push π.ker.subtype x.val)) = _
    rw [hu.value,fixed_rel (fix hc _) hr.2,sub_zero]
  intro x hx hz
  change focus π t (raw x) + desc b (N (push π (raw x))) = 0
  rw [focus_eq ht (raw_degree hx),← raw_push,hz,map_zero,map_zero,map_zero,map_zero,sub_zero,add_zero]
  change u (one (tip 1)) (raw x) - c _ (raw (raw x)) = 0
  rw [raw_raw,map_zero,sub_zero,hu.closed _ (one_mem_degree rfl) x hx]

theorem transgress (hs : Function.Surjective π) (hq : Quiet π) (hl : LinearOnCopies D ℓ) :
    ∃ f : Form G, Extends π d ℓ f := by
  obtain ⟨_,hu,hw⟩ := seed_solved hs hq hl
  exact extend hu hw

#print axioms focus_global
#print axioms focus_eq
#print axioms constant_normal
#print axioms extend
#print axioms transgress

end WeightProof.Pass
