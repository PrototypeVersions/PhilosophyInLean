/-
Van Inwagen's Consequence Argument for incompatibilism.

Part of *Philosophy in Lean*: https://prototypeversions.github.io/PhilosophyInLean/consequence/

The main derivation treats `N` ("nobody has any choice about") as an unanalysed
operator obeying rules α and β, as van Inwagen does. A concrete "choice semantics"
for `N` is used only to build countermodels.
-/

namespace PhilosophyInLean.Consequence

/-- The setting of the argument: worlds, the operator `N`, and three propositions. -/
structure Setup where
  /-- Possible worlds. -/
  World : Type
  /-- `N p`: `p` is true, and nobody has, or ever had, any choice about whether `p`. -/
  N : (World → Prop) → Prop
  /-- A complete description of the world at some time in the remote past. -/
  P0 : World → Prop
  /-- The conjunction of the laws of nature. -/
  L : World → Prop
  /-- Any true proposition, e.g. "I did not raise my hand at noon". -/
  P : World → Prop

/-! ## The premises -/

/-- **Rule α.** Nobody has a choice about what is necessarily true. -/
def RuleAlpha (S : Setup) : Prop :=
  ∀ p : S.World → Prop, (∀ w, p w) → S.N p

/-- **Rule β.** If nobody has a choice about `p`, and nobody has a choice about
whether `p` leads to `q`, then nobody has a choice about `q`. -/
def RuleBeta (S : Setup) : Prop :=
  ∀ p q : S.World → Prop, S.N p → S.N (fun w => p w → q w) → S.N q

/-- **Fixed past.** Nobody has a choice about the remote past. -/
def FixedPast (S : Setup) : Prop := S.N S.P0

/-- **Fixed laws.** Nobody has a choice about the laws of nature. -/
def FixedLaws (S : Setup) : Prop := S.N S.L

/-- **Determinism.** At every world, the remote past and the laws together entail `P`. -/
def Determinism (S : Setup) : Prop := ∀ w, S.P0 w → S.L w → S.P w

/-- **Fixed past-and-laws.** Nobody has a choice about the past and the laws taken together. -/
def FixedPastAndLaws (S : Setup) : Prop := S.N (fun w => S.P0 w ∧ S.L w)

/-- **Closure.** Nobody has a choice about what is strictly entailed by something
nobody has a choice about. -/
def Closure (S : Setup) : Prop :=
  ∀ p q : S.World → Prop, (∀ w, p w → q w) → S.N p → S.N q

/-- **A choice about `P`.** The denial of the argument's conclusion: it is not the case
that nobody has a choice about `P`. -/
def ChoiceAboutP (S : Setup) : Prop := ¬ S.N S.P

/-! ## The argument -/

/-- **The Consequence Argument.** Van Inwagen's derivation, line by line. -/
theorem consequence_argument (S : Setup) (alpha : RuleAlpha S) (beta : RuleBeta S)
    (past : FixedPast S) (laws : FixedLaws S) (det : Determinism S) : S.N S.P := by
  have step3 : S.N (fun w => S.P0 w → (S.L w → S.P w)) :=
    alpha (fun w => S.P0 w → (S.L w → S.P w)) det
  have step5 : S.N (fun w => S.L w → S.P w) :=
    beta S.P0 (fun w => S.L w → S.P w) past step3
  exact beta S.L S.P laws step5

/-- **α and β give Agglomeration** (McKay and Johnson): from `N p` and `N q`, infer
`N (p ∧ q)`. -/
theorem agglomeration (S : Setup) (alpha : RuleAlpha S) (beta : RuleBeta S)
    (p q : S.World → Prop) (hp : S.N p) (hq : S.N q) : S.N (fun w => p w ∧ q w) := by
  have h1 : S.N (fun w => p w → (q w → p w ∧ q w)) :=
    alpha (fun w => p w → (q w → p w ∧ q w)) (fun _ a b => ⟨a, b⟩)
  have h2 : S.N (fun w => q w → p w ∧ q w) :=
    beta p (fun w => q w → p w ∧ q w) hp h1
  exact beta q (fun w => p w ∧ q w) hq h2

/-- **A β-free route.** With the joint premise, closure under entailment suffices. -/
theorem joint_route (S : Setup) (closure : Closure S) (joint : FixedPastAndLaws S)
    (det : Determinism S) : S.N S.P :=
  closure (fun w => S.P0 w ∧ S.L w) S.P (fun w h => det w (And.left h) (And.right h)) joint

/-- **Another route:** α and β with the joint premise (no separate fixity premises). -/
theorem joint_beta_route (S : Setup) (alpha : RuleAlpha S) (beta : RuleBeta S)
    (joint : FixedPastAndLaws S) (det : Determinism S) : S.N S.P :=
  beta (fun w => S.P0 w ∧ S.L w) S.P joint
    (alpha (fun w => (S.P0 w ∧ S.L w) → S.P w) (fun w h => det w (And.left h) (And.right h)))

/-- **Another route:** closure and β, with the separate fixity premises (no α). -/
theorem closure_beta_route (S : Setup) (beta : RuleBeta S) (closure : Closure S)
    (past : FixedPast S) (laws : FixedLaws S) (det : Determinism S) : S.N S.P :=
  beta S.L S.P laws (closure S.P0 (fun w => S.L w → S.P w) (fun w h0 hl => det w h0 hl) past)

/-! ## Choice semantics, for countermodels -/

/-- An agent's options, each with the set of worlds it might lead to. -/
structure ChoiceModel where
  /-- Possible worlds. -/
  World : Type
  /-- The actual world. -/
  actual : World
  /-- The agent's options. -/
  Opt : Type
  /-- `outcome o w`: taking option `o` might lead to world `w`. -/
  outcome : Opt → World → Prop

/-- Choice semantics for `N`: `p` is actually true, and no option guarantees that
`p` is false (every option might leave `p` true). -/
def ChoiceModel.N (C : ChoiceModel) (p : C.World → Prop) : Prop :=
  p C.actual ∧ ∀ o, ∃ w, C.outcome o w ∧ p w

/-- The argument's setting, read in a choice model. -/
def ChoiceModel.setup (C : ChoiceModel) (P0 L P : C.World → Prop) : Setup :=
  { World := C.World, N := C.N, P0 := P0, L := L, P := P }

theorem ChoiceModel.alpha_holds (C : ChoiceModel) (P0 L P : C.World → Prop)
    (hne : ∀ o, ∃ w, C.outcome o w) : RuleAlpha (C.setup P0 L P) := by
  intro p hp
  refine ⟨hp _, fun o => ?_⟩
  obtain ⟨w, hw⟩ := hne o
  exact ⟨w, hw, hp w⟩

theorem ChoiceModel.closure_holds (C : ChoiceModel) (P0 L P : C.World → Prop) :
    Closure (C.setup P0 L P) := by
  intro p q hpq hp
  refine ⟨hpq _ (And.left hp), fun o => ?_⟩
  obtain ⟨w, hw, hpw⟩ := And.right hp o
  exact ⟨w, hw, hpq w hpw⟩

/-- When each option leads to exactly one world, β holds. -/
theorem ChoiceModel.beta_holds_of_deterministic (C : ChoiceModel) (P0 L P : C.World → Prop)
    (f : C.Opt → C.World) (hf : ∀ o w, C.outcome o w → w = f o) :
    RuleBeta (C.setup P0 L P) := by
  intro p q hp hpq
  refine ⟨(And.left hpq) (And.left hp), fun o => ?_⟩
  obtain ⟨w1, hw1, hp1⟩ := And.right hp o
  obtain ⟨w2, hw2, hpq2⟩ := And.right hpq o
  have e1 : w1 = f o := hf o w1 hw1
  have e2 : w2 = f o := hf o w2 hw2
  subst e1
  subst e2
  exact ⟨f o, hw1, hpq2 hp1⟩

/-! ### Model 1: two ways things could go (β fails) -/

/-- Three worlds. -/
inductive W3 where
  /-- Everything as it actually is; `P` is true. -/
  | actual
  /-- Same past, but a law is broken; `P` is false. -/
  | miracle
  /-- A different past, same laws; `P` is false. -/
  | otherPast
  deriving DecidableEq

/-- Two options. -/
inductive Act where
  | refrain
  | act
  deriving DecidableEq

/-- Refraining leads to the actual world; acting leads either to a miracle or to
a different past, and the agent cannot control which. -/
def splitOutcome : Act → W3 → Prop
  | .refrain, w => w = .actual
  | .act, w => w = .miracle ∨ w = .otherPast

abbrev splitModel : ChoiceModel where
  World := W3
  actual := .actual
  Opt := Act
  outcome := splitOutcome

abbrev splitSetup : Setup :=
  splitModel.setup (fun w => w ≠ W3.otherPast) (fun w => w ≠ W3.miracle) (fun w => w = W3.actual)

theorem split_alpha : RuleAlpha splitSetup :=
  splitModel.alpha_holds _ _ _ (fun o => by
    cases o
    · exact ⟨W3.actual, rfl⟩
    · exact ⟨W3.miracle, Or.inl rfl⟩)

theorem split_closure : Closure splitSetup := splitModel.closure_holds _ _ _

theorem split_fixed_past : FixedPast splitSetup := by
  refine ⟨(by decide : W3.actual ≠ W3.otherPast), fun o => ?_⟩
  cases o
  · exact ⟨W3.actual, rfl, (by decide : W3.actual ≠ W3.otherPast)⟩
  · exact ⟨W3.miracle, Or.inl rfl, (by decide : W3.miracle ≠ W3.otherPast)⟩

theorem split_fixed_laws : FixedLaws splitSetup := by
  refine ⟨(by decide : W3.actual ≠ W3.miracle), fun o => ?_⟩
  cases o
  · exact ⟨W3.actual, rfl, (by decide : W3.actual ≠ W3.miracle)⟩
  · exact ⟨W3.otherPast, Or.inr rfl, (by decide : W3.otherPast ≠ W3.miracle)⟩

theorem split_determinism : Determinism splitSetup := by
  intro w h0 hl
  cases w
  · exact (rfl : W3.actual = W3.actual)
  · exact absurd (rfl : W3.miracle = W3.miracle) hl
  · exact absurd (rfl : W3.otherPast = W3.otherPast) h0

theorem split_choice : ChoiceAboutP splitSetup := by
  intro h
  obtain ⟨w, hw, hp⟩ := And.right h Act.act
  rcases (hw : w = W3.miracle ∨ w = W3.otherPast) with rfl | rfl
  · exact (by decide : ¬ (W3.miracle = W3.actual)) hp
  · exact (by decide : ¬ (W3.otherPast = W3.actual)) hp

/-- **Drop β.** Rule α, the fixed past, the fixed laws, determinism and closure all
hold, yet the agent has a choice about `P`. So β fails here, and so does the joint
premise. (The same structure as McKay and Johnson's coin-toss counterexample.) -/
theorem model_split :
    RuleAlpha splitSetup ∧ FixedPast splitSetup ∧ FixedLaws splitSetup ∧
      Determinism splitSetup ∧ Closure splitSetup ∧ ChoiceAboutP splitSetup ∧
      ¬ RuleBeta splitSetup ∧ ¬ FixedPastAndLaws splitSetup :=
  ⟨split_alpha, split_fixed_past, split_fixed_laws, split_determinism, split_closure,
   split_choice,
   fun beta => split_choice
     (consequence_argument splitSetup split_alpha beta split_fixed_past split_fixed_laws
       split_determinism),
   fun joint => split_choice (joint_route splitSetup split_closure joint split_determinism)⟩

/-! ### Two-world models (β holds; one other premise fails) -/

/-- Two worlds (`true` is actual) and two options; each option fixes a world. -/
abbrev twoWorld : ChoiceModel where
  World := Bool
  actual := true
  Opt := Bool
  outcome := fun o w => w = o

/-- True everywhere. -/
abbrev always : Bool → Prop := fun _ => True
/-- True only at the actual world. -/
abbrev atActual : Bool → Prop := fun w => w = true

theorem twoWorld_alpha (P0 L P : Bool → Prop) : RuleAlpha (twoWorld.setup P0 L P) :=
  twoWorld.alpha_holds P0 L P (fun o => ⟨o, rfl⟩)

theorem twoWorld_beta (P0 L P : Bool → Prop) : RuleBeta (twoWorld.setup P0 L P) :=
  twoWorld.beta_holds_of_deterministic P0 L P (fun o => o) (fun _ _ h => h)

theorem twoWorld_closure (P0 L P : Bool → Prop) : Closure (twoWorld.setup P0 L P) :=
  twoWorld.closure_holds P0 L P

theorem twoWorld_N_of_all (P0 L P p : Bool → Prop) (h : ∀ w, p w) :
    (twoWorld.setup P0 L P).N p :=
  ⟨h true, fun o => ⟨o, rfl, h o⟩⟩

theorem twoWorld_not_N (P0 L P p : Bool → Prop) (hp : ¬ p false) :
    ¬ (twoWorld.setup P0 L P).N p := by
  intro h
  obtain ⟨w, hw, hpw⟩ := And.right h false
  have e : w = false := hw
  subst e
  exact hp hpw

theorem false_ne_true' : ¬ (false = true) := by decide

/-- Same past, same laws, two possible futures. -/
abbrev indeterministicSetup : Setup := twoWorld.setup always always atActual

/-- **Drop determinism.** Every rule and fixity premise holds, but `P0 ∧ L` does not
settle `P`; the agent has a choice about `P`. -/
theorem model_indeterministic :
    RuleAlpha indeterministicSetup ∧ RuleBeta indeterministicSetup ∧
      FixedPast indeterministicSetup ∧ FixedLaws indeterministicSetup ∧
      FixedPastAndLaws indeterministicSetup ∧ Closure indeterministicSetup ∧
      ChoiceAboutP indeterministicSetup ∧ ¬ Determinism indeterministicSetup :=
  ⟨twoWorld_alpha always always atActual,
   twoWorld_beta always always atActual,
   twoWorld_N_of_all always always atActual always (fun _ => trivial),
   twoWorld_N_of_all always always atActual always (fun _ => trivial),
   twoWorld_N_of_all always always atActual (fun w => always w ∧ always w)
     (fun _ => ⟨trivial, trivial⟩),
   twoWorld_closure always always atActual,
   twoWorld_not_N always always atActual atActual false_ne_true',
   fun det => false_ne_true' (det false trivial trivial)⟩

/-- Same past; if the agent acts, a law is broken. -/
abbrev miracleSetup : Setup := twoWorld.setup always atActual atActual

/-- **Drop the fixed laws.** A "local miracle" compatibilism: had the agent acted
otherwise, a law would have been broken. -/
theorem model_miracle :
    RuleAlpha miracleSetup ∧ RuleBeta miracleSetup ∧ FixedPast miracleSetup ∧
      Determinism miracleSetup ∧ Closure miracleSetup ∧ ChoiceAboutP miracleSetup ∧
      ¬ FixedLaws miracleSetup ∧ ¬ FixedPastAndLaws miracleSetup :=
  ⟨twoWorld_alpha always atActual atActual,
   twoWorld_beta always atActual atActual,
   twoWorld_N_of_all always atActual atActual always (fun _ => trivial),
   fun _ _ hl => hl,
   twoWorld_closure always atActual atActual,
   twoWorld_not_N always atActual atActual atActual false_ne_true',
   twoWorld_not_N always atActual atActual atActual false_ne_true',
   twoWorld_not_N always atActual atActual (fun w => always w ∧ atActual w)
     (fun h => false_ne_true' (And.right h))⟩

/-- Same laws; if the agent acts, the past would have been different. -/
abbrev otherPastSetup : Setup := twoWorld.setup atActual always atActual

/-- **Drop the fixed past.** Had the agent acted otherwise, the past would have been
different. -/
theorem model_other_past :
    RuleAlpha otherPastSetup ∧ RuleBeta otherPastSetup ∧ FixedLaws otherPastSetup ∧
      Determinism otherPastSetup ∧ Closure otherPastSetup ∧ ChoiceAboutP otherPastSetup ∧
      ¬ FixedPast otherPastSetup ∧ ¬ FixedPastAndLaws otherPastSetup :=
  ⟨twoWorld_alpha atActual always atActual,
   twoWorld_beta atActual always atActual,
   twoWorld_N_of_all atActual always atActual always (fun _ => trivial),
   fun _ h0 _ => h0,
   twoWorld_closure atActual always atActual,
   twoWorld_not_N atActual always atActual atActual false_ne_true',
   twoWorld_not_N atActual always atActual atActual false_ne_true',
   twoWorld_not_N atActual always atActual (fun w => atActual w ∧ always w)
     (fun h => false_ne_true' (And.left h))⟩

/-! ### Model 5: an artificial model where α fails -/

/-- `N` holds of exactly one proposition. Nobody defends this reading; it shows only
that rule α is not idle. -/
abbrev pastOnlySetup : Setup where
  World := Bool
  N := fun p => p = atActual
  P0 := atActual
  L := atActual
  P := always

theorem pastOnly_choice : ChoiceAboutP pastOnlySetup := by
  intro h
  have e : always false = atActual false := congrFun (h : always = atActual) false
  exact false_ne_true' (e.mp trivial)

theorem pastOnly_beta : RuleBeta pastOnlySetup := by
  intro p q hp hpq
  have hpf : ¬ p false := fun x =>
    false_ne_true' ((congrFun (hp : p = atActual) false).mp x)
  have himp : p false → q false := fun x => absurd x hpf
  exact absurd ((congrFun (hpq : (fun w => p w → q w) = atActual) false).mp himp)
    false_ne_true'

/-- **Drop α.** β, both fixity premises and determinism hold, and the agent has a
choice about `P`; rule α fails. -/
theorem model_without_alpha :
    RuleBeta pastOnlySetup ∧ FixedPast pastOnlySetup ∧ FixedLaws pastOnlySetup ∧
      Determinism pastOnlySetup ∧ ChoiceAboutP pastOnlySetup ∧ ¬ RuleAlpha pastOnlySetup :=
  ⟨pastOnly_beta, (rfl : atActual = atActual), (rfl : atActual = atActual),
   fun _ _ _ => trivial, pastOnly_choice,
   fun alpha => pastOnly_choice (alpha always (fun _ => trivial))⟩

/-- Declarations reported on the site. -/
def audited : List Lean.Name :=
  [``RuleAlpha, ``RuleBeta, ``FixedPast, ``FixedLaws, ``Determinism, ``FixedPastAndLaws,
   ``Closure, ``ChoiceAboutP,
   ``consequence_argument, ``agglomeration, ``joint_route, ``joint_beta_route,
   ``closure_beta_route,
   ``model_split, ``model_indeterministic, ``model_miracle, ``model_other_past,
   ``model_without_alpha]

end PhilosophyInLean.Consequence
