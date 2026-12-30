module

public import BeilinsonSoule.MovingTransport

/-!
The four-cycle module modulo differences of translates. Keeping the
difference on a closed packet, instead of taking differences one
four-list at a time, is essential in the final equivalence.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Moving

variable {X Y G : Type*}

def map3 (f : X → Y) : Three X → Three Y
  | (a,b,c) => (f a,f b,f c)

def map4 (f : X → Y) : Four X → Four Y
  | (a,b,c,d) => (f a,f b,f c,f d)

def map5 (f : X → Y) : Five X → Five Y := fun x => (map4 f x.1,f x.2)
def map6 (f : X → Y) : Six X → Six Y := fun y => (map5 f y.1,f y.2)

variable {Z : Type*}

theorem push_comp (g : Y → Z) (f : X → Y) (v : Free X) :
    push g (push f v) = push (g ∘ f) v := by
  have e : (push g).comp (push f) = push (g ∘ f) := by
    apply checkAtoms
    intro x
    simp
  exact DFunLike.congr_fun e v

theorem push_id (v : Free X) : push id v = v := by
  have e : push (id : X → X) = LinearMap.id := by
    apply checkAtoms
    intro x
    simp
  rw [e,LinearMap.id_apply]

theorem natural4 (f : X → Y) (z : Free (Four X)) :
    D4 (push (map4 f) z) = push (map3 f) (D4 z) := by
  have e : D4.comp (push (map4 f)) = (push (map3 f)).comp D4 := by
    apply checkAtoms
    rintro ⟨a,b,c,d⟩
    simp only [LinearMap.comp_apply,D4,push_atom,eval_atom,map3,map4,d4,map_sub,map_add]
  exact DFunLike.congr_fun e z

theorem natural5 (f : X → Y) (z : Free (Five X)) :
    D5 (push (map5 f) z) = push (map4 f) (D5 z) := by
  have e : D5.comp (push (map5 f)) = (push (map4 f)).comp D5 := by
    apply checkAtoms
    rintro ⟨⟨a,b,c,d⟩,e⟩
    simp only [LinearMap.comp_apply,D5,push_atom,eval_atom,map4,map5,d5,map_sub,map_add]
  exact DFunLike.congr_fun e z

theorem natural6 (f : X → Y) (z : Free (Six X)) :
    D6 (push (map6 f) z) = push (map5 f) (D6 z) := by
  have e : D6.comp (push (map6 f)) = (push (map5 f)).comp D6 := by
    apply checkAtoms
    rintro ⟨⟨⟨a,b,c,d⟩,e⟩,g⟩
    simp only [LinearMap.comp_apply,D6,push_atom,eval_atom,map4,map5,map6,d6,map_sub,map_add]
  exact DFunLike.congr_fun e z

theorem all_atoms {V : Type*} [AddCommGroup V] [Module ℚ V] (f : Free X →ₗ[ℚ] V)
    (S : Submodule ℚ V) (h : ∀ x, f (atom x) ∈ S) (c : Free X) : f c ∈ S := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact S.zero_mem
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  | single a r =>
    have e : Finsupp.single a r = r • atom a := by simp [atom]
    rw [e,map_smul]
    exact S.smul_mem r (h a)

theorem tail_map (f : X → Y) (u : X) (c : Free (Four X)) :
    push (map5 f) (push (tail5 u) c) = push (tail5 (f u)) (push (map4 f) c) := by
  rw [push_comp,push_comp]
  rfl

def fixedMoves (ρ : G → X → X) : Submodule ℚ (Free (Five X)) :=
  Submodule.span ℚ {v | ∃ g z, push (map5 (ρ g)) z - z = v}

def fixedRows (ρ : G → X → X) : Submodule ℚ (Free (Four X)) :=
  Submodule.span ℚ {v | ∃ g c, push (map4 (ρ g)) c - c = v}

def closedMoves (ρ : G → X → X) : Submodule ℚ (Free (Four X)) :=
  Submodule.span ℚ {v | ∃ g c, D4 c = 0 ∧ push (map4 (ρ g)) c - c = v}

theorem closedMoves_le (ρ : G → X → X) :
    closedMoves ρ ≤ fixedRows ρ ⊓ LinearMap.ker D4 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,c,hc,rfl⟩
  refine ⟨Submodule.subset_span ⟨g,c,rfl⟩,?_⟩
  apply LinearMap.mem_ker.mpr
  rw [map_sub,natural4,hc,map_zero,sub_zero]

theorem closedMoves_eq (p : X) (ρ : G → X → X) :
    (fixedMoves ρ).map D5 = closedMoves ρ := by
  unfold fixedMoves closedMoves
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨_,⟨g,z,rfl⟩,rfl⟩
    exact ⟨g,D5 z,D4_D5 z,by rw [map_sub,natural5]⟩
  · rintro ⟨g,c,hc,rfl⟩
    obtain ⟨z,rfl⟩ := (exact4 p c).mp hc
    exact ⟨_,⟨g,z,rfl⟩,by rw [map_sub,natural5]⟩

theorem terminal_equivalence (p : X) (ρ : G → X → X) :
    (∀ z, D5 z ∈ fixedRows ρ → ∃ r ∈ fixedMoves ρ, ∃ y, r + D6 y = z) ↔
      fixedRows ρ ⊓ LinearMap.ker D4 = closedMoves ρ := by
  rw [descent p,closedMoves_eq p]
  exact ⟨fun h => le_antisymm (fun c e => h c e.1 e.2) (closedMoves_le ρ),
    fun h c hc eq => by rw [← h]; exact ⟨hc,eq⟩⟩

end BeilinsonSoule.Moving
