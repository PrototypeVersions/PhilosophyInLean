/-
Myers' paradox (Myers 2019, "A Paradox Involving Representational States and Activities",
Thought 8) and Priest's dialetheic analysis (Priest 2021, "Myers' paradox", Thought 10).

Part of *Philosophy in Lean*: https://prototypeversions.github.io/PhilosophyInLean/myers/

Classical reading: propositions are sets of worlds; `B w p` says that at world `w` someone,
at some time, occurrently believes `p`. The paradoxical scenario is a world `star` (Myers'
μ*). Lean shows the scenario's six conditions cannot all hold at any world of any model.

Priest's reading: the logic LP (truth values true / both / false). Lean checks which
inference forms the argument uses are LP-valid; disjunctive syllogism is not.
-/

namespace PhilosophyInLean.Myers

/-- A possible-worlds model for Myers' paradox. -/
structure Frame where
  /-- Possible worlds. -/
  World : Type
  /-- `B w p`: at world `w`, someone at some time occurrently believes `p`. -/
  B : World → (World → Prop) → Prop
  /-- `W`: some narwhal weighs more than 1.5 t. -/
  W : World → Prop
  /-- The scenario world (Myers' μ*). -/
  star : World

/-- `q` strictly entails `p`: it entails `p` but is not entailed by `p`. -/
def Stronger {α : Type} (q p : α → Prop) : Prop :=
  (∀ v, q v → p v) ∧ ¬ (∀ v, p v → q v)

/-- At `w`, someone truly believes a proposition that strictly entails `p`. -/
def TrueStrongerBelief (M : Frame) (p : M.World → Prop) (w : M.World) : Prop :=
  ∃ q, Stronger q p ∧ M.B w q ∧ q w

/-- `R`: no one at any time truly believes a proposition that entails `W` but is not
entailed by `W`. -/
def R (M : Frame) : M.World → Prop := fun w => ¬ TrueStrongerBelief M M.W w

/-- `N`: the same, for `¬W`. -/
def N (M : Frame) : M.World → Prop := fun w => ¬ TrueStrongerBelief M (fun v => ¬ M.W v) w

/-- The proposition `W ∧ R`. -/
def WR (M : Frame) : M.World → Prop := fun w => M.W w ∧ R M w

/-- The proposition `¬W ∧ N`. -/
def NWN (M : Frame) : M.World → Prop := fun w => ¬ M.W w ∧ N M w

/-! ## The premises -/

/-- **P1 · Omar's belief.** At μ*, Omar occurrently believes `W ∧ R`. -/
def OmarBelieves (M : Frame) : Prop := M.B M.star (WR M)

/-- **P2 · Omar's is the only one.** At μ*, no other proposition that strictly entails `W`
is ever believed. -/
def OmarOnly (M : Frame) : Prop :=
  ∀ q, Stronger q M.W → M.B M.star q → q = WR M

/-- **P3 · Sarah's belief.** At μ*, Sarah occurrently believes `¬W ∧ N`. -/
def SarahBelieves (M : Frame) : Prop := M.B M.star (NWN M)

/-- **P4 · Sarah's is the only one.** At μ*, no other proposition that strictly entails
`¬W` is ever believed. -/
def SarahOnly (M : Frame) : Prop :=
  ∀ q, Stronger q (fun v => ¬ M.W v) → M.B M.star q → q = NWN M

/-- **P5 · `W ∧ R` strictly entails `W`.** It entails `W`, but `W` does not entail it. -/
def StrictW (M : Frame) : Prop := Stronger (WR M) M.W

/-- **P6 · `¬W ∧ N` strictly entails `¬W`.** -/
def StrictNotW (M : Frame) : Prop := Stronger (NWN M) (fun v => ¬ M.W v)

/-! ## The argument -/

/-- **Lemma 1.** No one, at any world, truly believes `W ∧ R`. -/
theorem lemma1 (M : Frame) (sw : StrictW M) (w : M.World) :
    ¬ (M.B w (WR M) ∧ WR M w) := by
  intro h
  exact (And.right (And.right h)) ⟨WR M, sw, And.left h, And.right h⟩

/-- **Lemma 2.** No one, at any world, truly believes `¬W ∧ N`. -/
theorem lemma2 (M : Frame) (sn : StrictNotW M) (w : M.World) :
    ¬ (M.B w (NWN M) ∧ NWN M w) := by
  intro h
  exact (And.right (And.right h)) ⟨NWN M, sn, And.left h, And.right h⟩

/-- **(iii) `R` is true at μ*.** The only candidate is Omar's belief, which Lemma 1 says
is not true. -/
theorem r_at_star (M : Frame) (only : OmarOnly M) (sw : StrictW M) : R M M.star := by
  intro h
  obtain ⟨q, hq, hb, ht⟩ := h
  have e : q = WR M := only q hq hb
  subst e
  exact lemma1 M sw M.star ⟨hb, ht⟩

/-- **(iv) `W` is false at μ*.** Omar's belief is not true, yet its second conjunct is. -/
theorem w_false_at_star (M : Frame) (omar : OmarBelieves M) (only : OmarOnly M)
    (sw : StrictW M) : ¬ M.W M.star :=
  fun hw => lemma1 M sw M.star ⟨omar, hw, r_at_star M only sw⟩

/-- **(iv′), constructively.** From Sarah's side: `W` is not false at μ*. -/
theorem w_not_false_at_star (M : Frame) (sarah : SarahBelieves M) (only : SarahOnly M)
    (sn : StrictNotW M) : ¬ ¬ M.W M.star := by
  intro hnw
  have hn : N M M.star := by
    intro h
    obtain ⟨q, hq, hb, ht⟩ := h
    have e : q = NWN M := only q hq hb
    subst e
    exact lemma2 M sn M.star ⟨hb, ht⟩
  exact lemma2 M sn M.star ⟨sarah, hnw, hn⟩

/-- **(iv′) as Myers states it: `W` is true at μ*.** This step uses classical logic. -/
theorem w_true_at_star (M : Frame) (sarah : SarahBelieves M) (only : SarahOnly M)
    (sn : StrictNotW M) : M.W M.star :=
  Classical.byContradiction (w_not_false_at_star M sarah only sn)

/-- **The paradox.** The six conditions cannot all hold at one world. Constructive: the
contradiction needs no classical step. -/
theorem paradox (M : Frame) (omar : OmarBelieves M) (omarOnly : OmarOnly M)
    (sarah : SarahBelieves M) (sarahOnly : SarahOnly M) (sw : StrictW M)
    (sn : StrictNotW M) : False :=
  w_not_false_at_star M sarah sarahOnly sn (w_false_at_star M omar omarOnly sw)

/-! ## A countermodel: drop P5 (`W` already entails `R`) -/

/-- Three worlds. -/
inductive Wd where
  | star
  | b
  | b2
  deriving DecidableEq

/-- The proposition true at exactly one world. -/
abbrev single (x : Wd) : Wd → Prop := fun w => w = x

/-- Beliefs: at μ*, `{μ*}` and `{b2}` are believed; at `b`, `{b}`; at `b2`, nothing. -/
def nsBelief : Wd → (Wd → Prop) → Prop
  | .star, q => q = single .star ∨ q = single .b2
  | .b, q => q = single .b
  | .b2, _ => False

/-- `W` is true only at μ*, so nothing is strictly stronger than `W` except the empty
proposition, and `W` entails `R`. -/
abbrev nonstrictModel : Frame where
  World := Wd
  B := nsBelief
  W := single .star
  star := .star

theorem ns_R (w : Wd) : R nonstrictModel w := by
  intro h
  obtain ⟨q, hs, hb, _⟩ := h
  obtain ⟨hsub, hnot⟩ := hs
  cases w with
  | star =>
    rcases (hb : q = single .star ∨ q = single .b2) with e | e
    · subst e
      exact hnot (fun _ hv => hv)
    · subst e
      exact (by decide : ¬ (Wd.b2 = Wd.star)) (hsub Wd.b2 rfl)
  | b =>
    have e : q = single .b := hb
    subst e
    exact (by decide : ¬ (Wd.b = Wd.star)) (hsub Wd.b rfl)
  | b2 => exact hb

theorem ns_WR : WR nonstrictModel = single .star :=
  funext fun w => propext ⟨fun h => And.left h, fun h => ⟨h, ns_R w⟩⟩

theorem ns_not_N_b : ¬ N nonstrictModel Wd.b := by
  intro hN
  apply hN
  refine ⟨single .b, ⟨?_, ?_⟩, rfl, rfl⟩
  · intro v hv
    have e : v = Wd.b := hv
    subst e
    exact (by decide : ¬ (Wd.b = Wd.star))
  · intro h
    exact (by decide : ¬ (Wd.b2 = Wd.b)) (h Wd.b2 (by decide : ¬ (Wd.b2 = Wd.star)))

theorem ns_N_b2 : N nonstrictModel Wd.b2 := by
  intro h
  obtain ⟨_, _, hb, _⟩ := h
  exact hb

theorem ns_NWN : NWN nonstrictModel = single .b2 := by
  funext w
  apply propext
  cases w with
  | star =>
    exact ⟨fun h => ((And.left h) rfl).elim,
           fun h => ((by decide : ¬ (Wd.star = Wd.b2)) h).elim⟩
  | b =>
    exact ⟨fun h => (ns_not_N_b (And.right h)).elim,
           fun h => ((by decide : ¬ (Wd.b = Wd.b2)) h).elim⟩
  | b2 =>
    exact ⟨fun _ => rfl, fun _ => ⟨(by decide : ¬ (Wd.b2 = Wd.star)), ns_N_b2⟩⟩

/-- **Drop P5.** If `W` already entails `R`, Lemma 1 fails and the scenario is consistent:
P1–P4 and P6 hold at μ*, while P5 fails. -/
theorem model_nonstrict :
    OmarBelieves nonstrictModel ∧ OmarOnly nonstrictModel ∧ SarahBelieves nonstrictModel ∧
      SarahOnly nonstrictModel ∧ StrictNotW nonstrictModel ∧ ¬ StrictW nonstrictModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show nsBelief .star (WR nonstrictModel)
    exact Or.inl ns_WR
  · intro q hs hb
    obtain ⟨hsub, hnot⟩ := hs
    rcases (hb : q = single .star ∨ q = single .b2) with e | e
    · subst e
      exact (hnot (fun _ hv => hv)).elim
    · subst e
      exact ((by decide : ¬ (Wd.b2 = Wd.star)) (hsub Wd.b2 rfl)).elim
  · show nsBelief .star (NWN nonstrictModel)
    exact Or.inr ns_NWN
  · intro q hs hb
    obtain ⟨hsub, _⟩ := hs
    rcases (hb : q = single .star ∨ q = single .b2) with e | e
    · subst e
      exact ((hsub Wd.star rfl) rfl).elim
    · subst e
      exact ns_NWN.symm
  · show Stronger (NWN nonstrictModel) (fun v => ¬ nonstrictModel.W v)
    rw [ns_NWN]
    refine ⟨?_, ?_⟩
    · intro v hv
      have e : v = Wd.b2 := hv
      subst e
      exact (by decide : ¬ (Wd.b2 = Wd.star))
    · intro h
      exact (by decide : ¬ (Wd.b = Wd.b2)) (h Wd.b (by decide : ¬ (Wd.b = Wd.star)))
  · intro hs
    obtain ⟨_, hnot⟩ := (hs : Stronger (WR nonstrictModel) nonstrictModel.W)
    rw [ns_WR] at hnot
    exact hnot (fun _ hv => hv)

/-! ## Priest's reading: the logic LP -/

namespace LP

/-- LP truth values: true only, both true and false, false only. -/
inductive V where
  | t
  | b
  | f
  deriving DecidableEq

def neg : V → V
  | .t => .f
  | .b => .b
  | .f => .t

def conj : V → V → V
  | .f, _ => .f
  | _, .f => .f
  | .b, _ => .b
  | _, .b => .b
  | .t, .t => .t

def disj (x y : V) : V := neg (conj (neg x) (neg y))

/-- Designated values: those that are at least true. -/
abbrev Des (v : V) : Prop := v ≠ .f

/-- **Disjunctive syllogism fails in LP.** From `G` and `¬(G ∧ M)`, `¬M` does not follow:
take `G` both true and false and `M` true. This is the step Priest says breaks Myers'
argument. -/
theorem ds_invalid : ¬ ∀ g m : V, Des g → Des (neg (conj g m)) → Des (neg m) :=
  fun h => h .b .t (by decide) (by decide) rfl

/-- **Priest's counter-valuation.** `G` both, `M` true: both premises designated, the
conclusion `¬M` not. -/
theorem priest_countervaluation :
    Des V.b ∧ Des (neg (conj V.b V.t)) ∧ ¬ Des (neg V.t) := by decide

/-- **Excluded middle holds in LP** (Stage 1 of the argument uses it). -/
theorem lem_valid : ∀ a : V, Des (disj a (neg a)) := by
  intro a
  cases a <;> decide

/-- **Modus ponens for the material conditional fails in LP.** -/
theorem material_mp_invalid : ¬ ∀ a c : V, Des (disj (neg a) c) → Des a → Des c :=
  fun h => h .b .f (by decide) (by decide) rfl

/-- **Simplification holds in LP.** -/
theorem simplification_valid : ∀ a c : V, Des (conj a c) → Des c := by
  intro a c
  cases a <;> cases c <;> decide

/-- **Explosion fails in LP:** a contradiction does not entail everything. -/
theorem explosion_invalid : ¬ ∀ a c : V, Des a → Des (neg a) → Des c :=
  fun h => h .b .f (by decide) (by decide) rfl

end LP

/-- **Disjunctive syllogism is classically valid** (two truth values). -/
theorem ds_classical (g m : Prop) : g → ¬ (g ∧ m) → ¬ m :=
  fun hg hn hm => hn ⟨hg, hm⟩

/-- Declarations reported on the site. -/
def audited : List Lean.Name :=
  [``OmarBelieves, ``OmarOnly, ``SarahBelieves, ``SarahOnly, ``StrictW, ``StrictNotW,
   ``lemma1, ``lemma2, ``r_at_star, ``w_false_at_star, ``w_not_false_at_star,
   ``w_true_at_star, ``paradox, ``model_nonstrict,
   ``LP.ds_invalid, ``LP.priest_countervaluation, ``LP.lem_valid, ``LP.material_mp_invalid,
   ``LP.simplification_valid, ``LP.explosion_invalid, ``ds_classical]

end PhilosophyInLean.Myers
