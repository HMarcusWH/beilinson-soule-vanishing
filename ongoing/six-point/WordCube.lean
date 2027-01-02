import WordPaths

/-!
Split every sum of missing-colour spaces at once. For the arrow marked j
the correction at S reads just the coordinate S without j. The reverse
formula is an actual inverse on the enlarged space.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I J V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def cut (L : Submodule k V) : V →ₗ[k] V :=
  Submodule.projection _ _ (Classical.choose_spec L.exists_isCompl).symm

theorem cut_kill {L : Submodule k V} {x : V} (hx : x ∈ L) : cut L x = 0 :=
  Submodule.projection_apply_right (Classical.choose_spec L.exists_isCompl).symm ⟨x,hx⟩

theorem cut_defect (L : Submodule k V) (x : V) : x - cut L x ∈ L :=
  Submodule.sub_projection_mem _ x

abbrev Cube (I V : Type) := Set I → V
abbrev Family (k I V : Type) [Field k] [AddCommGroup V] [Module k V] :=
  Set I → Submodule k V

def Faces (p q : Family k I V) (j : I) (a : V ≃ₗ[k] V) : Prop :=
  ∀ s : Set I, j ∉ s → ∀ x ∈ p s, a x ∈ q s

def shift (p q : Family k I V) (j : I) (a : V ≃ₗ[k] V) : Cube I V →ₗ[k] Cube I V where
  toFun w s := a (w s) + (cut (q s) (a (w (s \ {j}))) - a (cut (p s) (w (s \ {j}))))
  map_add' x y := by
    funext s
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' c w := by
    funext s
    simp [smul_add, smul_sub]

variable {p q : Family k I V} {a : V ≃ₗ[k] V} {j : I}

theorem shift_defect (h : Faces p q j a) (w : Cube I V) (s : Set I) (hj : j ∉ s) :
    shift p q j a w s - a (w s) ∈ q s := by
  have ee : s \ {j} = s := by ext i; simp; exact fun hi e => hj (e ▸ hi)
  change a (w s) + (cut (q s) (a (w (s \ {j}))) - a (cut (p s) (w (s \ {j})))) - _ ∈ _
  rw [ee, add_sub_cancel_left]
  have hx := h s hj _ (cut_defect (p s) (w s))
  rw [map_sub] at hx
  simpa only [sub_sub_sub_cancel_left] using (q s).sub_mem hx (cut_defect (q s) (a (w s)))

theorem shift_inverse (hp : Monotone p) (hq : Monotone q)
    (h : Faces p q j a) (g : Faces q p j a.symm) (w : Cube I V) :
    shift q p j a.symm (shift p q j a w) = w := by
  funext s
  let t := s \ {j}
  have jt : j ∉ t := fun ht => ht.2 rfl
  have ts : t ⊆ s := Set.sdiff_subset
  have hw := shift_defect h w t jt
  have kq := cut_kill (hq ts hw)
  rw [map_sub,sub_eq_zero] at kq
  have kp := cut_kill (hp ts (g t jt _ hw))
  rw [map_sub, a.symm_apply_apply, map_sub, sub_eq_zero] at kp
  change a.symm (shift p q j a w s) + (cut (p s) (a.symm (shift p q j a w t)) -
    a.symm (cut (q s) (shift p q j a w t))) = _
  rw [kp,kq]
  change a.symm (a (w s) + (cut (q s) (a (w t)) - a (cut (p s) (w t)))) + _ = _
  rw [map_add,map_sub,a.symm_apply_apply,a.symm_apply_apply]
  abel

def extendArrow (hp : Monotone p) (hq : Monotone q)
    (h : Faces p q j a) (g : Faces q p j a.symm) : Cube I V ≃ₗ[k] Cube I V :=
  { shift p q j a with
    invFun := shift q p j a.symm
    left_inv := shift_inverse hp hq h g
    right_inv := shift_inverse hq hp g h }

#print axioms cut_kill
#print axioms cut_defect
#print axioms shift_defect
#print axioms shift_inverse

end WeightProof.Recognizable
