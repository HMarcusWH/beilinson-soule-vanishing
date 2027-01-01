import PassBox

/-!
Insertion of a quotient mark at the head of the vertical tuple.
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


def inside (π : G →* P) (h : Box G P) : Box G P :=
  (Finsupp.linearCombination ℚ (fun s : Slat G => (h.flip (one s)).comp (cone (π s.head)))).flip

theorem inside_one (π : G →* P) (h : Box G P) (y : Chain P) (s : Slat G) :
    inside π h y (one s) = h (cone (π s.head) y) (one s) := by
  rw [inside,LinearMap.flip_apply,one,Finsupp.linearCombination_single,one_smul]
  rfl

theorem inside_equiv (he : EquivBox π h) : EquivBox π (inside π h) := by
  intro a y x
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 := he a (cone (π s.head) y) (one s)
  rw [shift,send_cone,shift,send_one] at h1
  rw [shift,shift,send_one,inside_one,inside_one,head_map,map_mul]
  exact congrArg (x s • ·) h1

theorem inside_rel (ht : ∀ y ∈ Degree P (p+1), ∀ x ∈ Degree G q,
    h (raw y) x = b y (push π x))
    (y : Chain P) (hy : y ∈ Degree P p) (x : Chain G) (hx : x ∈ Degree G q) :
    h y x - inside π h (raw y) x - inside (MonoidHom.id P) b y (push π x) =
      ε y • (Finsupp.linearCombination ℚ
        (fun s : Slat G => h (one (tip (π s.head))) (one s)) x) := by
  rw [expand x]
  simp only [map_sum,map_smul,← Finset.sum_sub_distrib,← smul_sub,Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hl : s.len = q := (Finsupp.mem_supported _ _).mp hx hs
  have he := ht _ (cone_degree (π s.head) hy) _ (one_mem_degree hl)
  rw [raw_cone,map_sub,map_sub,map_smul,LinearMap.sub_apply,LinearMap.sub_apply,
    LinearMap.smul_apply] at he
  rw [inside_one,push_one,inside_one,head_map,MonoidHom.id_apply]
  rw [push_one] at he
  rw [← he,one,Finsupp.linearCombination_single,one_smul]
  simp only [one]
  rw [sub_sub_cancel,smul_comm]

theorem inside_step (ht : ∀ y ∈ Degree P (p+1+1), ∀ x ∈ Degree G q,
    h (raw y) x = b y (push π x))
    (y : Chain P) (hy : y ∈ Degree P (p+1)) (x : Chain G) (hx : x ∈ Degree G q) :
    h y x = inside π h (raw y) x + inside (MonoidHom.id P) b y (push π x) := by
  have he := inside_rel ht y hy x hx
  rw [eps_zero hy,zero_smul,sub_eq_zero,sub_eq_iff_eq_add'] at he
  exact he

#print axioms inside_one
#print axioms inside_equiv
#print axioms inside_rel
#print axioms inside_step

end WeightProof.Pass
