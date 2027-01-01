import PassSpread

/-!
Erase a mixed obstruction after testing it on pairs of ordinary cycles.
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


def MixedZero (π : G →* P) (p q : ℕ) (h : Box G P) :=
  ∀ y ∈ Cycle P p, ∀ z ∈ Cycle π.ker q, h y (push π.ker.subtype z) = 0

def Modifiable (π : G →* P) (p q : ℕ) (A : Set (Box G P)) :=
  ∀ h ∈ A, ∀ c : Box G P, EquivBox π c → VClosed p q c → h - c.comp raw ∈ A

theorem normalize (hs : Function.Surjective π) (hq : Quiet π) (hh : EquivBox π h)
    (hv : VClosed p q h) {y : Chain P} (hy : y ∈ Degree P p)
    {x : Chain G} (hx : RelCycle π.ker q x) : h (N y) x = h y x := by
  refine eq_on_degree ((h.flip x).comp N) (h.flip x) ?_ hy
  intro s hl
  obtain ⟨a,ha⟩ := hs s.head⁻¹
  have he := hh a (one s) x
  rw [silent hq (fix hh _) (hv (shift (π a) (one s)) (send_degree _ (one_mem_degree hl))) a hx,ha,
    shift,send_one] at he
  rw [LinearMap.comp_apply,N_one]
  exact he

theorem on_relative (hh : EquivBox π h) (hv : VClosed p q h)
    (hz : MixedZero π p q h) {y : Chain P} (hy : y ∈ Cycle P p)
    {x : Chain G} (hx : RelCycle π.ker q x) : h y x = 0 := by
  obtain ⟨r,he⟩ := transport_retraction π.ker
  rw [reduce hx r he (fix hh y) (hv y (graded_le hy.1))]
  exact hz y hy _ (projected_cycle hx.1 hx.2 r he)

theorem fan_closed (hs : Function.Surjective π) {f : Slat P → Form G}
    (hc : ∀ s, Closed q (f s)) : VClosed p q (fan hs f) := by
  intro y _ x hx
  rw [expand y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [fan_one,shift,← raw_send,hc _ _ (send_degree _ hx),smul_zero]

theorem modify (hs : Function.Surjective π) (hq : Quiet π) (hh : EquivBox π h)
    (hv : VClosed (p+1) q h) (hz : MixedZero π (p+1) q h) :
    ∃ c : Box G P, EquivBox π c ∧ VClosed p q c ∧
      ∀ y ∈ Degree P (p+1), Kills π.ker q ((h - c.comp raw) y) := by
  obtain ⟨r,hr,he⟩ := Grid.section_exists P p
  let f (s : Slat P) := h (r (one s))
  have hf (s) : Fixed π.ker (f s) := fix hh _
  have hc (s) : Closed q (f s) := hv _ (graded_le (hr _))
  refine ⟨fan hs f,fan_equiv hs hf,fan_closed hs hc,?_⟩
  intro y hy x hx he'
  have ht : RelCycle π.ker q x := ⟨hx,he'⟩
  have hfan (z : Chain P) : fan hs f z x = h (r (N z)) x := by
    rw [expand z]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [fan_one,silent hq (hf _) (hc _) _ ht,N_one]
  have hbd : bd y ∈ Boundary P p := ⟨N y,N_graded hy,bd_N y⟩
  have hcy : N y - r (bd y) ∈ Cycle P (p+1) := by
    refine ⟨(Graded P _).sub_mem (N_graded hy) (hr _),?_⟩
    change bd _ = 0
    rw [map_sub,bd_N,he _ hbd,sub_self]
  have hw := on_relative hh hv hz hcy ht
  rw [map_sub,LinearMap.sub_apply,normalize hs hq hh hv hy ht] at hw
  rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply,hfan,← bd_eq]
  exact hw

#print axioms normalize
#print axioms on_relative
#print axioms fan_closed
#print axioms modify

end WeightProof.Pass
