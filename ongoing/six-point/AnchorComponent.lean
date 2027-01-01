import AnchorPaths

/-!
Project to a single connected component of the labelled graph. Every other
component is sent to one constant tuple. This allows different basings on
different components without enlarging any one of their loop groups.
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

def chart (ρ : H →* F) (U : Subgroup H) (d : ℕ) (x : Chain H) (a : H) :=
  ρ (a * route U d x a)

def chartAt (ρ : H →* F) (U : Subgroup H) (d : ℕ) (x : Chain H) (r a : H) :=
  if root U d x a = r then chart ρ U d x a else 1

theorem chart_compatible (ρ : H →* F) (U : Subgroup H) (hx : x ∈ Degree H (d+1)) :
    Compatible ρ (chart ρ U d x) (liftFace U (d+1) x) := by
  have he : chart ρ U d x = coordinates ρ (ρ ∘ route U d x) :=
    funext fun a => map_mul ρ _ _
  rw [he]
  exact gauge_compatible ρ (fun _ _ h => congrArg ρ (route_gauge U d x _ _ h)) hx

theorem chart_matches (hd : 3 ≤ d) (ρ : H →* F) (U : Subgroup H) (hx : x ∈ Degree H (d+1))
    (r : H) : Matches ((loops U d x r).map ρ) (chartAt ρ U d x r) U d x := by
  intro s hs a ha b hb
  by_cases he : a = b
  · exact ⟨1,Subgroup.one_mem _,fun v _ => by rw [he,mul_one]⟩
  have ht : 2 ≤ (outside U d s).card := Finset.one_lt_card.mpr ⟨a,ha,b,hb,he⟩
  obtain ⟨hf,v,hv⟩ := base_block hd ((Finsupp.mem_supported _ _).mp hx hs) ht
  have hh (w) (hw : w ∈ baseSet U d s) (t : H) : v*t⁻¹*(w*t⁻¹)⁻¹ ∈ U := by
    simpa [mul_inv_rev,← mul_assoc] using hf v hv w hw
  have hr (w) (hw : w ∈ baseSet U d s) (t : H) :
      root U d x (w*t⁻¹) = root U d x (v*t⁻¹) := (root_eq (.stay (hh w hw t))).symm
  have hr' (w) (hw : w ∈ baseSet U d s) (t : H) :
      route U d x (w*t⁻¹) = route U d x (v*t⁻¹) := (route_gauge U d x _ _ (hh w hw t)).symm
  have p : Walk U d x (v*a⁻¹) (v*b⁻¹) (a*b⁻¹) := .step (Finset.mem_filter.mpr ⟨hs,ht⟩) ha hb hv
  by_cases h : root U d x (v*a⁻¹) = r
  · have hm := based_edge p
    rw [h] at hm
    refine ⟨_,⟨_,hm,rfl⟩,fun w hw => ?_⟩
    rw [chartAt,chartAt,hr w hw a,hr w hw b,← root_eq p,ite_eq_left h,ite_eq_left h,chart,chart,
      hr' w hw a,hr' w hw b,← map_mul]
    simp [← mul_assoc]
  refine ⟨1,Subgroup.one_mem _,fun w hw => ?_⟩
  rw [chartAt,chartAt,hr w hw a,hr w hw b,← root_eq p,ite_eq_right h,ite_eq_right h,mul_one]

def contribution (ρ : H →* F) (U : Subgroup H) (d : ℕ) (x : Chain H) (r : H) :=
  N (send (chartAt ρ U d x r) (liftFace U (d+1) x))

theorem component_origin (hd : 3 ≤ d) (ρ : H →* F) (hx : x ∈ Degree H (d+1))
    (h0 : liftFace U d (bd x) = 0) (r : H) :
    ComesFrom ((loops U d x r).map ρ) d (contribution ρ U d x r)
      (x.support.card * flowCost (d+1)) := by
  obtain ⟨hm,cb⟩ := lift_bound U hx
  rw [Nat.add_sub_cancel] at hm
  obtain ⟨z,hz,he,hb⟩ := from_subgroup (send_degree _ hm)
    (relative_boundary hd hx h0 (chart_matches hd ρ U hx r))
  exact ⟨z,hz,he,hb.trans ((map_bound _ _).trans cb)⟩

theorem constant_boundary (F : Type) [Group F] (hd : 3 ≤ d) (hx : x ∈ Degree H (d+1))
    (h0 : liftFace U d (bd x) = 0) :
    N (send (fun _ => (1 : F)) (liftFace U (d+1) x)) ∈ Boundary F d := by
  have hm := (lift_bound U hx).1
  rw [Nat.add_sub_cancel] at hm
  have hh : Matches ⊥ (fun _ => (1 : F)) U d x := by
    intro s _ a _ b _
    exact ⟨1,Subgroup.one_mem _,fun _ _ => one_mul _⟩
  have hr := relative_boundary hd hx h0 hh
  have he := annihilate LinearMap.id (fun a ha y => by
    have e : a = 1 := ha
    simp [e,shift]
    exact send_id _) hr
  obtain ⟨y,hy,ey,_⟩ := fill_of_lift (by omega : 0 < d)
    (send_degree (fun _ => (1 : F)) hm) he rfl
  exact ⟨y,hy,ey⟩

#print axioms chart_compatible
#print axioms chart_matches
#print axioms component_origin
#print axioms constant_boundary

end WeightProof.Anchor
