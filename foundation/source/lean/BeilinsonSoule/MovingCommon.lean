module

public import BeilinsonSoule.MovingOdd

/-!
Test the unpaired fixed faces by a single simultaneous lift. The two
independent conditions on the lift are affine cancellation and an
inversion sign. The statement includes the converse and the
restriction to a generating set in the two-variable filling.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Moving

variable {G X : Type*} [Group G] [MulAction G X]

def CommonLift (H : Set G) (s : G) (X : Type*) [MulAction G X] : Prop :=
  ∀ z ∈ affine3 H X, z ∈ odd3 s X → D3 z ∈ alt2 X →
    ∃ t ∈ affine4 H X, t ∈ odd4 s X ∧ D4 t - z ∈ alt3 X

def splitRows (H : Set G) (s : G) (X : Type*) [MulAction G X] :=
  (affine4 H X ⊓ rowCycles X) ⊔ (odd4 s X ⊓ rowCycles X)

variable {H : Set G} {s : G}

theorem common_iff_split (p : X) (hp : ∀ g ∈ H, g • p = p) (hs : s*s = 1) :
    CommonLift H s X ↔
      (affine4 H X ⊔ odd4 s X) ⊓ rowCycles X ≤ splitRows H s X := by
  constructor
  · intro test w hw
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw.1
    have e : D4 a + D4 b ∈ alt3 X := by rw [← map_add]; exact hw.2
    have ho : D4 a ∈ odd3 s X := by
      have l : push (map3 (act s)) (D4 b) + D4 b ∈ alt3 X := odd4_d hb
      change push (map3 (act s)) (D4 a) + D4 a ∈ alt3 X
      have v := (alt3 X).add_mem (alt3_image (act s) e) e
      rw [map_add,add_add_add_comm] at v
      exact ((alt3 X).add_mem_iff_left l).mp v
    obtain ⟨t,ta,tb,ht⟩ := test (D4 a) (affine4_d ha) ho
      (by rw [D3_D4]; exact Submodule.zero_mem _)
    have ea : D4 (a-t) ∈ alt3 X := by rw [map_sub]; simpa only [neg_sub] using (alt3 X).neg_mem ht
    have eb : D4 (t+b) ∈ alt3 X := by
      rw [map_add]
      have k := (alt3 X).add_mem ht e
      rwa [← add_assoc,sub_add_cancel] at k
    exact Submodule.mem_sup.mpr ⟨a-t,⟨(affine4 H X).sub_mem ha ta,ea⟩,
      t+b,⟨(odd4 s X).add_mem tb hb,eb⟩,by abel⟩
  · intro split z ha hb hz
    obtain ⟨b,he,eq⟩ := odd3_lift p hs hb hz
    let a := join3 p z
    have ea : a ∈ affine4 H X := affine3_join p hp ha
    have e : D4 a - z ∈ alt3 X := join3_mod p hz
    have c : a-b ∈ rowCycles X := by
      change D4 (a-b) ∈ alt3 X
      rw [map_sub, ← sub_sub_sub_cancel_right (D4 a) (D4 b) z]
      exact (alt3 X).sub_mem e eq
    have h := split (show a-b ∈ (affine4 H X ⊔ odd4 s X) ⊓ rowCycles X from ⟨Submodule.mem_sup.mpr
      ⟨a,ea,-b,(odd4 s X).neg_mem he,(sub_eq_add_neg a b).symm⟩,c⟩)
    obtain ⟨u,hu,v,hv,f⟩ := Submodule.mem_sup.mp h
    have g : a-u = b+v := by rw [sub_eq_iff_eq_add.mp f.symm]; abel
    refine ⟨a-u, (affine4 H X).sub_mem ea hu.1, ?_, ?_⟩
    · rw [g]
      exact (odd4 s X).add_mem he hv.1
    · rw [map_sub,sub_right_comm]
      exact (alt3 X).sub_mem e hu.2

theorem split_le (p : X) (hp : ∀ g ∈ H, g • p = p) :
    splitRows H s X ≤ relations G X :=
  sup_le (fun _ h => affine4_close p hp h.1 h.2) (fun _ h => odd4_close p h.1 h.2)

/-- The single telescoping argument used for both row spaces. -/
theorem jumps_generate {U : Set G} (gen : Subgroup.closure U = ⊤)
    (L : Submodule ℚ (Free (Four X))) (P : Free (Four X) → Prop)
    (stable : ∀ g : G, ∀ w, P w → P (push (map4 (act g)) w))
    (start : ∀ g ∈ U, ∀ w, P w → jump g w ∈ L) :
    ∀ g : G, ∀ w, P w → jump g w ∈ L := by
  intro g
  have gU : g ∈ Subgroup.closure U := by rw [gen]; trivial
  induction gU using Subgroup.closure_induction with
  | mem a h => exact start _ h
  | one =>
    intro w _
    rw [jump,LinearMap.sub_apply,LinearMap.id_apply,act_id,sub_self]
    exact L.zero_mem
  | mul a b _ _ ha hb =>
    intro w hw
    have h := L.add_mem (ha _ (stable b w hw)) (hb w hw)
    simp only [jump,LinearMap.sub_apply,LinearMap.id_apply,sub_add_sub_cancel,← act_mul] at h
    exact h
  | inv a _ ha =>
    intro w hw
    have h := L.neg_mem (ha _ (stable a⁻¹ w hw))
    simp only [jump,LinearMap.sub_apply,LinearMap.id_apply,← act_mul,mul_inv_cancel,
      act_id,neg_sub] at h
    exact h

theorem rows_eq (hs : s*s = 1) (gen : Subgroup.closure (insert s H) = ⊤) :
    rows G X = affine4 H X ⊔ odd4 s X := by
  let L := affine4 H X ⊔ odd4 s X
  have a : affine4 H X ≤ L := le_sup_left
  have n : odd4 s X ≤ L := le_sup_right
  have l : alt4 X ≤ rows G X := le_sup_right
  have r (g : G) (w : Free (Four X)) : jump g w ∈ rows G X :=
    (le_sup_left : fixedRows (act (G:=G)) ≤ rows G X)
      (Submodule.subset_span ⟨g,w,rfl⟩)
  apply le_antisymm
  · have all : ∀ g : G, ∀ w : Free (Four X), True → jump g w ∈ L := by
      refine jumps_generate gen L (fun _ => True) (by intros; trivial) ?_
      rintro g (rfl | hg) w _
      · exact n (odd4_jump hs w)
      · exact a (affine4_jump hg w)
    refine sup_le (Submodule.span_le.mpr ?_) ((le_sup_right : alt4 X ≤ affine4 H X).trans a)
    rintro _ ⟨g,w,rfl⟩
    exact all g w trivial
  · refine sup_le (sup_le (Submodule.span_le.mpr ?_) l) ?_
    · rintro _ ⟨g,_,w,rfl⟩
      exact r g w
    · intro w hw
      have e : push (map4 (act s)) w + w ∈ alt4 X := hw
      apply half_cancel
      convert (rows G X).sub_mem (l e) (r s w) using 1
      rw [jump,LinearMap.sub_apply,LinearMap.id_apply]
      abel

theorem relations_eq (p : X) (hp : ∀ g ∈ H, g • p = p)
    (hs : s*s = 1) (gen : Subgroup.closure (insert s H) = ⊤) :
    relations G X = splitRows H s X := by
  let L := splitRows H s X
  have a : affine4 H X ⊓ rowCycles X ≤ L := le_sup_left
  have b : odd4 s X ⊓ rowCycles X ≤ L := le_sup_right
  have all : ∀ g : G, ∀ w : Free (Four X), D4 w = 0 → jump g w ∈ L := by
    refine jumps_generate gen L (fun w => D4 w = 0) ?_ ?_
    · intro g w hw
      rw [natural4,hw,map_zero]
    · intro g hg w hw
      have cl : jump g w ∈ rowCycles X := by
        change D4 (jump g w) ∈ alt3 X
        rw [jump,LinearMap.sub_apply,LinearMap.id_apply,map_sub,natural4,hw,map_zero,sub_zero]
        exact Submodule.zero_mem _
      rcases hg with rfl | m
      · exact b ⟨odd4_jump hs w,cl⟩
      · exact a ⟨affine4_jump m w,cl⟩
  refine le_antisymm (sup_le (Submodule.span_le.mpr ?_) ?_) (split_le p hp)
  · rintro _ ⟨g,w,h,rfl⟩
    exact all g w h
  · intro w hw
    exact a ⟨(le_sup_right : alt4 X ≤ _) hw,alt4_boundary hw⟩

theorem relation_packet (p : X) {w : Free (Four X)} (hw : D4 w ∈ alt3 X) :
    packet (1:G) w ∈ allAlt G X ↔ w ∈ relations G X := by
  constructor
  · intro h
    let u := D5 (push (prepend5 p) w)
    have hu : packet (1:G) u ∈ allAlt G X :=
      (change_frame p hw _ le_sup_right).mp h
    have r := two_alt_necessary p (D4_D5 _) hu
    rw [identified,Submodule.map_sup,closedMoves_eq p] at r
    obtain ⟨a,ha,_,⟨b,hb,rfl⟩,e⟩ := Submodule.mem_sup.mp r
    have eq : a + D5 b = u := e
    refine Submodule.mem_sup.mpr ⟨a,ha,D5 b + (w-u),
      (alt4 X).add_mem (alt_boundary hb) (correct_frame p hw), ?_⟩
    rw [← add_assoc,eq]
    abel
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,two_le_all (two_suffice ha),_,
      alt_tail (first 1) (alt4_image inc hb),rfl⟩

/-- The projective-star criterion in terms of actual triple chains. -/
theorem common_terminal (p : X) (hp : ∀ g ∈ H, g • p = p)
    (hs : s*s = 1) (gen : Subgroup.closure (insert s H) = ⊤) :
    CommonLift H s X ↔
      ∀ w ∈ rows G X, D4 w ∈ alt3 X →
        packet (1:G) w ∈ generatedMenu (insert s H) X := by
  rw [common_iff_split p hp hs, ← rows_eq hs gen, ← relations_eq p hp hs gen]
  exact ⟨fun h w hw he => (terminal_generators p gen he).mp
    ((relation_packet p he).mpr (h ⟨hw,he⟩)),
    fun h w hw => (relation_packet p hw.2).mp
      ((terminal_generators p gen hw.2).mpr (h w hw.1 hw.2))⟩

theorem common_fixed (p : X) (hp : ∀ g ∈ H, g • p = p)
    (hs : s*s = 1) (gen : Subgroup.closure (insert s H) = ⊤) :
    CommonLift H s X ↔
      ∀ z, D5 z ∈ rows G X → ∃ r ∈ identified G X, ∃ y, r + D6 y = z := by
  rw [common_terminal p hp hs gen]
  exact (terminal_universal p _ le_sup_right gen).symm

end BeilinsonSoule.Moving
