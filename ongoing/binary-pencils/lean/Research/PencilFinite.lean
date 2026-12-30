module

public import Research.PencilBlocks
public import Research.PencilResolvent

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace BeilinsonSoule.Pencils

open Module LinearMap Submodule

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {K Q : Type*} [AddCommGroup K] [Module F K] [AddCommGroup Q] [Module F Q]
variable (H : V →ₗ[F] V) (L : K →ₗ[F] V) (D : V →ₗ[F] Q)


def Tested : Prop := ∀ k, ∀ i ≤ finrank F (ker D), D ((H^[i]) (L k)) = 0

def Covers (a : F) : Prop := ∀ k, ∃ u, (k,u) ∈ ker (pencil H L D a)

theorem covers_shift (a : F) (ha : a ≠ 0) :
    Covers H L D a ↔ ∀ k, ∃ w ∈ ker D, H w = L k + a • w := by
  constructor
  · intro h k
    obtain ⟨u,hu⟩ := h k
    have hh := (pencil_ker H L D a ha k (-u)).mp (by rwa [neg_neg])
    exact ⟨_,hh.2,hh.1⟩
  · intro h k
    obtain ⟨w,hw,eq⟩ := h k
    exact ⟨_,(pencil_ker H L D a ha k w).mpr ⟨eq,hw⟩⟩

theorem tested_of_invariant (S : Submodule F V) (hS : S ≤ ker D)
    (hi : ∀ y ∈ S, H y ∈ S) (hL : ∀ k, L k ∈ S) : Tested H L D :=
  fun k i _ => mem_ker.mp (hS (orbit_inside H S (hL k) hi i))

theorem inverse_inside (a : F) (ha : Function.Injective (shift H a))
    (S : Submodule F V) [FiniteDimensional F S] (hi : ∀ y ∈ S, H y ∈ S)
    {x : V} (hx : x ∈ S) : ∃ w ∈ S, H w = x + a • w := by
  have hc : ∀ y ∈ S, shift H a y ∈ S :=
    fun y hy => S.sub_mem (hi y hy) (S.smul_mem a hy)
  have hj : Function.Injective ((shift H a).restrict hc) := by
    intro y z h
    exact Subtype.ext (ha (congrArg Subtype.val h))
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective hj ⟨x,hx⟩
  exact ⟨w,w.2,sub_eq_iff_eq_add.mp (congrArg Subtype.val hw : shift H a w = x)⟩

variable [FiniteDimensional F V]

theorem tested_iff_invariant :
    Tested H L D ↔ ∃ S : Submodule F V, S ≤ ker D ∧ (∀ y ∈ S, H y ∈ S) ∧ ∀ k, L k ∈ S := by
  constructor
  · intro h
    refine ⟨stay H (ker D) (finrank F (ker D)), stay_in H _ _,
       fun _ hz => invariant_stay H _ (stationary H _) hz, ?_⟩
    exact fun k => (stay_test H _ _ _).mpr (fun i hi => mem_ker.mpr (h k i hi))
  · rintro ⟨S,hS,hi,hL⟩
    exact tested_of_invariant H L D S hS hi hL

theorem tested_covers (ht : Tested H L D) (a : F) (ha : a ≠ 0)
    (hi : Function.Injective (shift H a)) : Covers H L D a := by
  obtain ⟨S,hS,hh,hL⟩ := (tested_iff_invariant H L D).mp ht
  apply (covers_shift H L D a ha).mpr
  intro k
  obtain ⟨w,hw,e⟩ := inverse_inside H a hi S hh (hL k)
  exact ⟨_,hS hw,e⟩

theorem tested_of_samples {ι : Type*} [Fintype ι] (a : ι → F)
    (ha : Function.Injective a) (hn : ∀ i, a i ≠ 0)
    (hsize : finrank F (ker D) < Fintype.card ι)
    (hc : ∀ i, Covers H L D (a i)) : Tested H L D := by
  intro k d _
  choose w hw he using fun i => (covers_shift H L D (a i) (hn i)).mp (hc i) k
  have hx := resolvent_span H (L k) (ker D) ha he hw hsize
  have hh := resolvent_span_invariant H (L k) he hx
  have hS : Submodule.span F (Set.range w) ≤ ker D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hw i
  exact mem_ker.mp (hS (orbit_inside H _ hx hh d))

theorem sample_test {ι : Type*} [Fintype ι] (a : ι → F)
    (ha : Function.Injective a) (hn : ∀ i, a i ≠ 0)
    (hsize : finrank F (ker D) < Fintype.card ι)
    (hi : ∀ i, Function.Injective (shift H (a i))) :
    Tested H L D ↔ ∀ i, Covers H L D (a i) :=
  ⟨fun h i => tested_covers H L D h (a i) (hn i) (hi i),
    tested_of_samples H L D a ha hn hsize⟩

end BeilinsonSoule.Pencils
