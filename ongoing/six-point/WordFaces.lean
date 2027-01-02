import WordCube

/-!
The old representation sits in the enlarged one via all complementary
projections. Off the omitted colour, the lifted arrows and their inverses
preserve a common coordinate space.
-/

noncomputable section
set_option autoImplicit false

open scoped Classical
open Module

namespace WeightProof.Recognizable

variable {k I J V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def chart (p : Family k I V) : V →ₗ[k] Cube I V :=
  LinearMap.pi fun s => cut (p s)

def limits (k : Type) [Field k] (i : I) (V : Type) [AddCommGroup V] [Module k V] :
    Submodule k (Cube I V) where
  carrier := {w | ∀ s, i ∈ s → w s = 0}
  add_mem' hx hy s hi := by simp [hx s hi, hy s hi]
  zero_mem' _ _ := rfl
  smul_mem' r _ hx s hi := by simp [hx s hi]

variable {p q : Family k I V} {a : V ≃ₗ[k] V} {j i : I}

theorem shift_chart (hp : Monotone p) (hq : Monotone q)
    (h : Faces p q j a) (x : V) :
    shift p q j a (chart p x) = chart q (a x) := by
  funext s
  let t := s \ {j}
  have jt : j ∉ t := fun ht => ht.2 rfl
  have ts : t ⊆ s := Set.sdiff_subset
  have kp := cut_kill (hp ts (cut_defect (p t) x))
  rw [map_sub,sub_eq_zero] at kp
  have kq := cut_kill (hq ts (h t jt _ (cut_defect (p t) x)))
  rw [map_sub,map_sub,sub_eq_zero] at kq
  change a (cut (p s) x) + (cut (q s) (a (cut (p t) x)) - a (cut (p s) (cut (p t) x))) =
    cut (q s) (a x)
  rw [← kp, ← kq]
  abel

theorem shift_limits (h : j ≠ i) {w : Cube I V} (hw : w ∈ limits k i V) :
    shift p q j a w ∈ limits k i V := by
  intro s hi
  have e : i ∈ s \ {j} := ⟨hi,h.symm⟩
  have a₁ : w s = 0 := hw s hi
  have a₂ : w (s \ {j}) = 0 := hw _ e
  change a (w s) + (cut (q s) (a (w (s \ {j}))) - a (cut (p s) (w (s \ {j})))) = 0
  simp [a₁,a₂]

variable (A : I → V ≃ₗ[k] V) (v : V)

def frame (j : I) : Cube I V ≃ₗ[k] Cube I V :=
  extendArrow (p := fromBase A v) (q := fromOther A v) (a := A j) (j := j)
    (fun _ _ => fromBase_mono A v) (fun _ _ => fromOther_mono A v)
    (fun _ hj _ => go_out A v hj) (fun _ hj _ => go_back A v hj)

def cone : Option I → Cube I V ≃ₗ[k] Cube I V
  | none => LinearEquiv.refl k _
  | some j => frame A v j

def embed : V →ₗ[k] Cube I V := chart (fromBase A v)

def inspect (I : Type) (l : V →ₗ[k] k) : Cube I V →ₗ[k] k :=
  l.comp (LinearMap.proj Set.univ)

theorem frame_apply (j : I) (x : V) :
    frame A v j (embed A v x) = chart (fromOther A v) (A j x) :=
  shift_chart (fun _ _ => fromBase_mono A v) (fun _ _ => fromOther_mono A v)
    (j := j) (a := A j) (fun _ hj _ => go_out A v hj) x

theorem embed_limits (i : I) : embed A v v ∈ limits k i V :=
  fun _ hi => cut_kill (fromBase_start A v ⟨i,hi⟩)

theorem inspect_limits (l : V →ₗ[k] k) (i : I) {w : Cube I V} (hw : w ∈ limits k i V) :
    inspect I l w = 0 := by
  change l (w Set.univ) = _
  rw [hw Set.univ (Set.mem_univ _),map_zero]

theorem inspect_embed {l : V →ₗ[k] k} (h : ReadsZero A v l) (x : V) :
    inspect I l (embed A v x) = l x := by
  have hx := fromBase_zero A v h (cut_defect (fromBase A v Set.univ) x)
  rw [LinearMap.mem_ker, map_sub,sub_eq_zero] at hx
  exact hx.symm

#print axioms shift_chart
#print axioms shift_limits
#print axioms frame_apply
#print axioms embed_limits
#print axioms inspect_limits
#print axioms inspect_embed

end WeightProof.Recognizable
