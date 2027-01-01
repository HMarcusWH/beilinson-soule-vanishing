import AnchorCocycle

/-!
Straightening a single edge to the prescribed paths of its endpoints.
The individual path assignment may fail equivariance. Its value on the
boundary of a one-chain is equivariant by the cocycle identity.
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

variable {G H : Type} [Group G] [Group H] {d : ℕ} {φ : G →* H}

def traceArc (p : PathsOver φ) : Chain G →ₗ[ℚ] Chain H :=
  Finsupp.linearCombination ℚ (fun s => (p.arcs s.head).path)

theorem trace_one (p : PathsOver φ) (s : Slat G) :
    traceArc p (one s) = (p.arcs s.head).path := by
  rw [traceArc,one,Finsupp.linearCombination_single,one_smul]

theorem trace_degree (p : PathsOver φ) (x : Chain G) : traceArc p x ∈ Degree H 1 := by
  rw [expand x,map_sum]
  refine (Degree H 1).sum_mem fun s _ => ?_
  rw [map_smul,trace_one]
  exact (Degree H 1).smul_mem _ (p.arcs s.head).degree

omit [Group G] in
theorem raw_edge (a b : G) : raw (one (add a (tip b))) = vertex b - vertex a := by
  have hm : one (tip b) ∈ Degree G 0 := Finsupp.single_mem_supported _ _ rfl
  change raw (one (add a (tip b))) = one (tip b) - one (tip a)
  rw [← cone_one,raw_cone,raw_zero hm,map_zero,sub_zero,ε_one,aug,Int.cast_one,one_smul]

omit [Group G] in
private theorem is_edge {s : Slat G} (hs : s.len = 1) : ∃ a b, s = add a (tip b) := by
  cases s with
  | tip a => simp [len] at hs
  | add a t =>
    cases t with
    | tip b => exact ⟨a,b,rfl⟩
    | add b t => simp [len] at hs

theorem trace_raw (p : PathsOver φ) {x : Chain G} (hx : x ∈ Degree G 1) :
    raw (traceArc p (raw x)) = push φ (raw x) := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨a,b,rfl⟩ := is_edge ((Finsupp.mem_supported _ _).mp hx hs)
  rw [raw_edge,vertex,vertex,map_sub,trace_one,trace_one,map_sub,Arc.bound,Arc.bound,
    path_endpoint,path_endpoint,sub_sub_sub_cancel_right,map_sub,push_one,push_one]
  rfl

theorem trace_shift (p : PathsOver φ) {x : Chain G} (hx : x ∈ Degree G 1) (g : G) :
    traceArc p (raw (shift g x)) = shift (φ g) (traceArc p (raw x)) := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨a,b,rfl⟩ := is_edge ((Finsupp.mem_supported _ _).mp hx hs)
  have he : shift g (one (add a (tip b))) = one (add (a*g) (tip (b*g))) := send_one _ _
  rw [he,raw_edge,raw_edge]
  simp only [vertex,map_sub,trace_one,head,cocycle,add_sub_add_right_eq_sub]

structure Straight (φ : G →* H) (d : ℕ) (e : Chain G →ₗ[ℚ] Chain H) : Prop where
  degree : ∀ x ∈ Degree G d, e x ∈ Degree H d
  cycle : ∀ x ∈ Degree G d, raw (e x) = 0
  equiv : ∀ x ∈ Degree G d, ∀ g, e (shift g x) = shift (φ g) (e x)

theorem start_straight (p : PathsOver φ) : Straight φ 1 (push φ - (traceArc p).comp raw) := by
  constructor
  · intro x hx
    exact (Degree H 1).sub_mem (send_degree _ hx) (trace_degree p _)
  · intro x hx
    rw [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,raw_push,trace_raw p hx,sub_self]
  intro x hx g
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,push_shift,trace_shift p hx,map_sub]

#print axioms trace_one
#print axioms trace_degree
#print axioms raw_edge
#print axioms trace_raw
#print axioms trace_shift
#print axioms start_straight

end WeightProof.Anchor
