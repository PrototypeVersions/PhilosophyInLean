/-
Fitch's paradox of knowability.

Part of *Philosophy in Lean*: https://prototypeversions.github.io/PhilosophyInLean/fitch/

House style (see CONTRIBUTING.md):
* every premise is a `def` with a docstring, so the site can show it;
* every theorem takes its premises as named hypotheses before the colon, so the
  audit can read off which premises a proof actually uses;
* every premise gets a countermodel showing it is needed.
-/

namespace PhilosophyInLean.Fitch

/-- A possible-worlds model of knowledge and knowability. A proposition is
represented by the set of worlds at which it is true. -/
structure Frame where
  /-- The worlds: ways things could be. -/
  World : Type
  /-- `Acc w v`: world `v` is possible relative to world `w`. -/
  Acc : World → World → Prop
  /-- `K p w`: at world `w`, proposition `p` is known (by someone, at some time). -/
  K : (World → Prop) → World → Prop

/-! ## The premises -/

/-- **P1 · Knowability.** Every truth could be known: if `p` is true at a world,
then at some world possible relative to it, `p` is known. -/
def Knowability (M : Frame) : Prop :=
  ∀ (p : M.World → Prop) (w : M.World), p w → ∃ v, M.Acc w v ∧ M.K p v

/-- **P2 · Factivity.** Only truths are known: whatever is known is true. -/
def Factivity (M : Frame) : Prop :=
  ∀ (p : M.World → Prop) (w : M.World), M.K p w → p w

/-- **P3 · Distribution.** Whoever knows a conjunction knows each conjunct. -/
def Distribution (M : Frame) : Prop :=
  ∀ (p q : M.World → Prop) (w : M.World),
    M.K (fun u => p u ∧ q u) w → M.K p w ∧ M.K q w

/-- **P4 · Non-omniscience.** Some truth is not known. -/
def NonOmniscience (M : Frame) : Prop :=
  ∃ (p : M.World → Prop) (w : M.World), p w ∧ ¬ M.K p w

/-! ## The argument -/

/-- **The Fitch sentence is unknowable.** Nobody can know a proposition of the
form "`p`, and nobody knows that `p`". Uses only Factivity and Distribution. -/
theorem fitch_sentence_unknowable (M : Frame) (fact : Factivity M) (dist : Distribution M)
    (p : M.World → Prop) (v : M.World) : ¬ M.K (fun u => p u ∧ ¬ M.K p u) v := by
  intro h
  have hd : M.K p v ∧ M.K (fun u => ¬ M.K p u) v := dist p (fun u => ¬ M.K p u) v h
  have hnk : ¬ M.K p v := fact (fun u => ¬ M.K p u) v hd.2
  exact hnk hd.1

/-- **No truth is unknown.** Knowability, Factivity and Distribution together
rule out any truth that is not known. Constructive: no classical logic. -/
theorem no_unknown_truths (M : Frame) (kp : Knowability M) (fact : Factivity M)
    (dist : Distribution M) (p : M.World → Prop) (w : M.World) : ¬ (p w ∧ ¬ M.K p w) := by
  intro h
  obtain ⟨v, _, hk⟩ := kp (fun u => p u ∧ ¬ M.K p u) w h
  exact fitch_sentence_unknowable M fact dist p v hk

/-- **The paradox.** The four premises cannot all hold. Constructive. -/
theorem paradox (M : Frame) (kp : Knowability M) (fact : Factivity M)
    (dist : Distribution M) (nonomni : NonOmniscience M) : False := by
  obtain ⟨p, w, h⟩ := nonomni
  exact no_unknown_truths M kp fact dist p w h

/-- **Every truth is known.** The famous form of the conclusion. This step,
from "no truth is unknown" to "every truth is known", uses classical logic. -/
theorem every_truth_known (M : Frame) (kp : Knowability M) (fact : Factivity M)
    (dist : Distribution M) (p : M.World → Prop) (w : M.World) (hp : p w) : M.K p w :=
  Classical.byContradiction fun hnk => no_unknown_truths M kp fact dist p w ⟨hp, hnk⟩

/-! ## Countermodels: each premise is needed -/

/-- One world, at which whatever is true is known. -/
abbrev omniscientModel : Frame where
  World := Unit
  Acc := fun _ _ => True
  K := fun p => p

/-- **Drop non-omniscience.** In a world where knowledge is just truth, P1–P3 all hold. -/
theorem model_without_nonomniscience :
    Knowability omniscientModel ∧ Factivity omniscientModel ∧ Distribution omniscientModel := by
  refine ⟨?_, ?_, ?_⟩
  · intro p w hp
    exact ⟨w, trivial, hp⟩
  · intro p w hk
    exact hk
  · intro p q w h
    exact h

/-- One world, at which nothing is known. -/
abbrev ignorantModel : Frame where
  World := Unit
  Acc := fun _ _ => True
  K := fun _ _ => False

/-- **Drop knowability.** Where nothing is known, P2–P4 all hold. -/
theorem model_without_knowability :
    Factivity ignorantModel ∧ Distribution ignorantModel ∧ NonOmniscience ignorantModel := by
  refine ⟨?_, ?_, ?_⟩
  · intro p w hk
    exact False.elim hk
  · intro p q w hk
    exact False.elim hk
  · refine ⟨fun _ => True, (), trivial, ?_⟩
    intro hk
    exact hk

/-- Two worlds. At `true`, everything is "known", falsehoods included; at `false`,
nothing is. -/
abbrev unfactiveModel : Frame where
  World := Bool
  Acc := fun _ _ => True
  K := fun _ w => w = true

/-- **Drop factivity.** If "knowledge" can be mistaken, P1, P3 and P4 all hold. -/
theorem model_without_factivity :
    Knowability unfactiveModel ∧ Distribution unfactiveModel ∧ NonOmniscience unfactiveModel := by
  refine ⟨?_, ?_, ?_⟩
  · intro p w _
    exact ⟨true, trivial, rfl⟩
  · intro p q w hk
    exact ⟨hk, hk⟩
  · refine ⟨fun _ => True, false, trivial, ?_⟩
    intro h
    exact absurd (h : false = true) (by decide)

/-- Two worlds. At `true`, every truth is known. At `false`, every truth is known
except the tautology. -/
abbrev undistributedModel : Frame where
  World := Bool
  Acc := fun _ _ => True
  K := fun q w => q w ∧ (w = true ∨ q ≠ fun _ => True)

/-- In `undistributedModel`, the tautology is unknown at world `false`. -/
theorem undistributed_tautology_unknown :
    ¬ undistributedModel.K (fun _ => True) false := by
  intro hk
  rcases And.right hk with h | h
  · exact absurd h (by decide)
  · exact h rfl

/-- **Drop distribution.** For a knower who can know a conjunction without knowing
its parts, P1, P2 and P4 all hold. -/
theorem model_without_distribution :
    Knowability undistributedModel ∧ Factivity undistributedModel ∧
      NonOmniscience undistributedModel := by
  refine ⟨?_, ?_, ?_⟩
  · intro q w hq
    exact Classical.byCases
      (fun (h : q = fun _ => True) =>
        ⟨true, trivial, (congrFun h true).mpr trivial, Or.inl rfl⟩)
      (fun h => ⟨w, trivial, hq, Or.inr h⟩)
  · intro q w hk
    exact And.left hk
  · exact ⟨fun _ => True, false, trivial, undistributed_tautology_unknown⟩

/-- And Distribution really does fail there, exactly at the Fitch sentence for the
tautology: it is known at `false`, though the tautology itself is not. -/
theorem undistributed_violates_distribution : ¬ Distribution undistributedModel := by
  intro dist
  have hkT : undistributedModel.K (fun _ => True) true := ⟨trivial, Or.inl rfl⟩
  have hne : (fun u => True ∧ ¬ undistributedModel.K (fun _ => True) u) ≠ fun _ => True := by
    intro h
    exact (And.right ((congrFun h true).mpr trivial)) hkT
  have hkF : undistributedModel.K (fun u => True ∧ ¬ undistributedModel.K (fun _ => True) u)
      false :=
    ⟨⟨trivial, undistributed_tautology_unknown⟩, Or.inr hne⟩
  exact undistributed_tautology_unknown
    (And.left (dist (fun _ => True) (fun u => ¬ undistributedModel.K (fun _ => True) u) false hkF))

/-! ## A restricted reading (in the spirit of Tennant's "Cartesian" restriction) -/

/-- **P1′ · Cartesian knowability.** A restricted knowability principle: every truth
*of a knowable kind* could be known. We render "of a knowable kind" semantically, as
"known at some world of the model" (a stand-in for Tennant's condition that `Kp` be
consistent). -/
def CartesianKnowability (M : Frame) : Prop :=
  ∀ (p : M.World → Prop) (w : M.World), (∃ u, M.K p u) → p w → ∃ v, M.Acc w v ∧ M.K p v

/-- **The restriction excludes exactly the instance Fitch needs.** Given Factivity and
Distribution, the Fitch sentence is never of a knowable kind. -/
theorem fitch_sentence_not_cartesian (M : Frame) (fact : Factivity M)
    (dist : Distribution M) (p : M.World → Prop) :
    ¬ ∃ u, M.K (fun x => p x ∧ ¬ M.K p x) u :=
  fun ⟨u, hu⟩ => fitch_sentence_unknowable M fact dist p u hu

/-- Two worlds. At `true`, every truth is known; at `false`, nothing is. -/
abbrev cartesianModel : Frame where
  World := Bool
  Acc := fun _ _ => True
  K := fun p w => w = true ∧ p w

/-- **Restrict knowability.** Cartesian knowability, Factivity, Distribution and
non-omniscience all hold together; unrestricted Knowability fails. -/
theorem model_cartesian :
    CartesianKnowability cartesianModel ∧ Factivity cartesianModel ∧
      Distribution cartesianModel ∧ NonOmniscience cartesianModel ∧
      ¬ Knowability cartesianModel := by
  have fact : Factivity cartesianModel := by
    intro p w hk
    exact And.right hk
  have dist : Distribution cartesianModel := by
    intro p q w hk
    exact ⟨⟨And.left hk, And.left (And.right hk)⟩, ⟨And.left hk, And.right (And.right hk)⟩⟩
  have nonomni : NonOmniscience cartesianModel := by
    refine ⟨fun _ => True, false, trivial, ?_⟩
    intro hk
    exact (by decide : ¬ (false = true)) (And.left hk)
  refine ⟨?_, fact, dist, nonomni, fun kp => paradox cartesianModel kp fact dist nonomni⟩
  intro p w hu _
  obtain ⟨u, hku⟩ := hu
  exact ⟨u, trivial, hku⟩

/-- Declarations reported on the site. -/
def audited : List Lean.Name :=
  [``Knowability, ``Factivity, ``Distribution, ``NonOmniscience, ``CartesianKnowability,
   ``fitch_sentence_not_cartesian, ``model_cartesian,
   ``fitch_sentence_unknowable, ``no_unknown_truths, ``paradox, ``every_truth_known,
   ``model_without_nonomniscience, ``model_without_knowability,
   ``model_without_factivity, ``model_without_distribution,
   ``undistributed_violates_distribution]

end PhilosophyInLean.Fitch
