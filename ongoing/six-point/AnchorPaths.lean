import AnchorGauges

/-!
The labelled graph of second-layer identifications. Vertices are represented
by elements of H. A change of representative in the same right coset has
identity label. The product around a based loop stabilizes that coset.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate
open WeightProof WeightProof.Cone
open scoped Classical

namespace WeightProof.Anchor

open WeightProof.Modular

variable {G H : Type} [Group G] [Group H] {d : ℕ} {U K : Subgroup H} {x : Chain H}

variable {F : Type} [Group F] {K' : Subgroup F} {f : H → F}

variable {a b e g h k l r : H}

inductive Walk (U : Subgroup H) (d : ℕ) (x : Chain H) : H → H → H → Prop
  | stay {a b : H} (h : a*b⁻¹ ∈ U) : Walk U d x a b 1
  | step {s : Slat H} (hs : s ∈ pairs U d x) {a b v : H}
      (ha : a ∈ outside U d s) (hb : b ∈ outside U d s) (hv : v ∈ baseSet U d s) :
      Walk U d x (v*a⁻¹) (v*b⁻¹) (a*b⁻¹)
  | comp {a b e g k : H} (p : Walk U d x a b g) (q : Walk U d x b e k) :
      Walk U d x a e (g*k)

theorem stationary (a : H) : Walk U d x a a 1 :=
  .stay (by rw [mul_inv_cancel];exact U.one_mem)

theorem reverse (p : Walk U d x a b g) : Walk U d x b a g⁻¹ := by
  induction p with
  | stay h =>
    rw [inv_one]
    exact .stay (by simpa [mul_inv_rev] using U.inv_mem h)
  | step hs ha hb hv =>
    rw [mul_inv_rev,inv_inv]
    exact .step hs hb ha hv
  | comp _ _ ip iq => rw [mul_inv_rev];exact .comp iq ip

theorem tracks (p : Walk U d x a b g) : a*g*b⁻¹ ∈ U := by
  induction p with
  | stay h => rwa [mul_one]
  | step hs ha hb hv =>
    simp only [← mul_assoc,mul_inv_rev,inv_inv,inv_mul_cancel_right,
      mul_inv_cancel]
    exact U.one_mem
  | comp _ _ ip iq =>
    simpa [← mul_assoc] using U.mul_mem ip iq

def loops (U : Subgroup H) (d : ℕ) (x : Chain H) (r : H) : Subgroup H where
  carrier := {g | Walk U d x r r g}
  one_mem' := stationary _
  mul_mem' := Walk.comp
  inv_mem' := reverse

theorem based (p : g ∈ loops U d x r) : r*g*r⁻¹ ∈ U := tracks p

def component (U : Subgroup H) (d : ℕ) (x : Chain H) (a : H) : Set H :=
  {b | ∃ g, Walk U d x a b g}

theorem same_component (p : Walk U d x a b g) :
    component U d x a = component U d x b := by
  ext y
  constructor
  · rintro ⟨k,q⟩
    exact ⟨_,(reverse p).comp q⟩
  rintro ⟨k,q⟩
  exact ⟨_,p.comp q⟩

private def pickElement (S : Set H) := if h : S.Nonempty then h.choose else 1

def root (U : Subgroup H) (d : ℕ) (x : Chain H) (a : H) :=
  pickElement (component U d x a)

theorem root_eq (p : Walk U d x a b g) : root U d x a = root U d x b :=
  congrArg pickElement (same_component p)

def routes (U : Subgroup H) (d : ℕ) (x : Chain H) (a : H) : Set H :=
  {g | Walk U d x a (root U d x a) g}

def route (U : Subgroup H) (d : ℕ) (x : Chain H) (a : H) :=
  pickElement (routes U d x a)

private theorem picked {S : Set H} (h : S.Nonempty) : pickElement S ∈ S := by
  unfold pickElement
  rw [dite_eq_left h]
  exact h.choose_spec

theorem to_root (a : H) : Walk U d x a (root U d x a) (route U d x a) := by
  have hc : (component U d x a).Nonempty := ⟨a,1,stationary _⟩
  have he : ∃ g, Walk U d x a (root U d x a) g := picked hc
  exact picked (S := routes U d x a) he

theorem route_gauge (U : Subgroup H) (d : ℕ) (x : Chain H) : Gauge U (route U d x) := by
  intro a b h
  have h' : Walk U d x a b 1 := .stay h
  refine congrArg pickElement ?_
  ext g
  change Walk U d x a (root U d x a) g ↔ Walk U d x b (root U d x b) g
  rw [root_eq h']
  constructor
  · intro p
    simpa only [inv_one,one_mul] using (reverse h').comp p
  intro p
  simpa only [one_mul] using h'.comp p

theorem based_edge (p : Walk U d x a b g) :
    (route U d x a)⁻¹ * g * route U d x b ∈ loops U d x (root U d x a) := by
  have he : Walk U d x b (root U d x a) (route U d x b) := by rw [root_eq p];exact to_root _
  exact ((reverse (to_root a)).comp p).comp he

#print axioms stationary
#print axioms reverse
#print axioms tracks
#print axioms based
#print axioms same_component
#print axioms root_eq
#print axioms to_root
#print axioms route_gauge
#print axioms based_edge

end WeightProof.Anchor
