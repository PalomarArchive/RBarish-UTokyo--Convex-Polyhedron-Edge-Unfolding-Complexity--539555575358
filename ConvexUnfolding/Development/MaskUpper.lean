module

public import ConvexUnfolding.Development.MaskBounds
public import ConvexUnfolding.Development.MaskStages
public import ConvexUnfolding.Machines.CountClock

/-! Single-tape deterministic upper bounds for exact counting and decision
on the unchanged weak and strong binary target languages. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained.MaskEnumeration

open Complexity TargetRuntime.BinaryArithmetic
open SectionF.RegisteredIteration SectionF.RegisteredSelection SectionE.RegisteredPairMaps SectionG SectionI.Strong

private theorem bin_canonical (u : Word) : Canonical (HullIndexing.binOf u) := by
  have h : ∀ n, Canonical (iter HullIndexing.incWord n []) := by
    intro n
    cases n with
    | zero => exact Or.inl rfl
    | succ j =>
      rw [iter_succ_outer, HullIndexing.incWord_eq]
      exact trim_canonical _
  simpa only [HullIndexing.binOf, pairWith, constWord, iterateWord_pair] using h u.length

theorem run_canonical (V : Word → Word) (bits : Word) : Canonical (run V bits) :=
  bin_canonical _

private theorem setup_stage : ScaledStage scale id setup := by
  obtain ⟨M,c,k,h⟩ := setup_reg
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,u,ht,hr,ho⟩ := h x
  exact ⟨t,u,Nat.le_trans ht (powerBound_mono _ _ (le_scale x)),hr,ho⟩

theorem count_stage {V} (hV : PolyTime V) : ScaledStage scale id (run V) :=
  stage_comp scale le_scale (stage_comp scale le_scale setup_stage table_clock) (finish_clock hV)

def CountUpper (target : Word → Nat) : Prop :=
  ∃ M : Machine, ∃ c k : Nat, ∀ bits, ∃ t u,
    t ≤ enumClock c k bits.length ∧ runInput M t bits = some (true,u) ∧
    value u.output = target bits ∧ Canonical u.output

def DecisionUpper (target : Word → Nat) : Prop :=
  ∃ M : Machine, ∃ c k : Nat, ∀ bits, ∃ t u,
    t ≤ enumClock c k bits.length ∧ runInput M t bits = some (decide (0 < target bits),u)

private theorem count_upper {V target} (hV : PolyTime V) (hv : ∀ bits, value (run V bits) = target bits) :
    CountUpper target := by
  obtain ⟨M,c,k,h⟩ := count_stage hV
  refine ⟨M,c,k,fun bits => ?_⟩
  obtain ⟨t,u,ht,hr,ho⟩ := h bits
  exact ⟨t,u,Nat.le_trans ht (scale_bound ..),hr,ho ▸ hv bits,ho ▸ run_canonical V bits⟩

private theorem dec_upper {V target} (hV : PolyTime V) (hv : ∀ bits, value (run V bits) = target bits) :
    DecisionUpper target := by
  obtain ⟨M,c,k,h⟩ := count_stage hV
  have hpoly := (((PolynomialBound.constant 3).mul (PolynomialBound.power c k)).add
    PolynomialBound.identity).add (PolynomialBound.constant 1)
  obtain ⟨c',k',hb⟩ := hpoly
  refine ⟨countToDecision M,c',k',fun bits => ?_⟩
  obtain ⟨t,u,ht,hr,ho⟩ := h bits
  obtain ⟨t',d,ht',hr'⟩ := countToDecision_runInput M bits t true u hr
  have hL := le_scale bits
  have b : t' ≤ 3*powerBound c k (scale bits)+scale bits+1 := by omega
  exact ⟨t',d,Nat.le_trans b (Nat.le_trans (hb _) (scale_bound ..)),by simpa only [ho,hv] using hr'⟩

theorem weak_upper_count : CountUpper BinaryTarget.count :=
  count_upper VerifierFinal.V_polyTime weak_count

theorem strong_upper_count : CountUpper StrongTarget.count :=
  count_upper StrongVerifier.VS_polyTime strong_count

theorem weak_upper_decision : DecisionUpper BinaryTarget.count :=
  dec_upper VerifierFinal.V_polyTime weak_count

theorem strong_upper_decision : DecisionUpper StrongTarget.count :=
  dec_upper StrongVerifier.VS_polyTime strong_count

/-- The decision bit of the physical machine decides the language, including on invalid input. -/
theorem decision_language {target : Word → Nat} {P : Language} (hd : DecisionUpper target)
    (hP : ∀ x, 0 < target x ↔ P x) :
    ∃ M : Machine, ∃ c k : Nat, ∀ x, ∃ t b u,
      t ≤ enumClock c k x.length ∧ runInput M t x = some (b,u) ∧ (b = true ↔ P x) := by
  obtain ⟨M,c,k,h⟩ := hd
  refine ⟨M,c,k,fun x => ?_⟩
  obtain ⟨t,u,ht,hr⟩ := h x
  exact ⟨t,_,u,ht,hr,decide_eq_true_iff.trans (hP x)⟩

theorem weak_language_clock :
    ∃ M : Machine, ∃ c k : Nat, ∀ x, ∃ t b u,
      t ≤ enumClock c k x.length ∧ runInput M t x = some (b,u) ∧ (b = true ↔ BinaryTarget.language x) :=
  decision_language weak_upper_decision BinaryTarget.count_positive_iff
theorem strong_language_clock :
    ∃ M : Machine, ∃ c k : Nat, ∀ x, ∃ t b u,
      t ≤ enumClock c k x.length ∧ runInput M t x = some (b,u) ∧ (b = true ↔ StrongTarget.language x) :=
  decision_language strong_upper_decision StrongTarget.count_positive_iff

#print axioms weak_upper_count
#print axioms strong_upper_count
#print axioms weak_language_clock
#print axioms strong_language_clock

end ConvexUnfolding.FineGrained.MaskEnumeration
