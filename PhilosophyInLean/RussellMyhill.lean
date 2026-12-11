/-
The Russell–Myhill paradox (Principles of Mathematics, Appendix B; rediscovered by Myhill).

Part of *Philosophy in Lean*: https://prototypeversions.github.io/PhilosophyInLean/russell-myhill/

For every class of propositions there is a proposition saying that everything in the class
is true. If propositions are fine-grained (distinct classes give distinct propositions),
Cantor's diagonal argument yields a contradiction.
-/

namespace PhilosophyInLean.RussellMyhill

/-- A domain of propositions, which conditions on propositions count as classes, and the
operation taking a class to the proposition that everything in it is true. -/
structure Structure where
  /-- The propositions. -/
  Prp : Type
  /-- `IsClass C`: the condition `C` determines a genuine class of propositions. -/
  IsClass : (Prp → Prop) → Prop
  /-- `allTrue C`: the proposition that every proposition in class `C` is true. -/
  allTrue : (Prp → Prop) → Prp

/-! ## The premises -/

/-- **P1 · Fine-grained propositions.** Distinct classes yield distinct propositions:
if "everything in C is true" is the same proposition as "everything in D is true",
then C and D are the same class. -/
def FineGrained (S : Structure) : Prop :=
  ∀ C D : S.Prp → Prop, S.IsClass C → S.IsClass D → S.allTrue C = S.allTrue D → C = D

/-- **P2 · Comprehension.** Every condition on propositions determines a class. -/
def Comprehension (S : Structure) : Prop := ∀ C : S.Prp → Prop, S.IsClass C

/-- The diagonal condition: being a proposition of the form "everything in C is true"
that is not itself in C. -/
def diagonal (S : Structure) : S.Prp → Prop :=
  fun p => ∃ C, S.IsClass C ∧ p = S.allTrue C ∧ ¬ C p

/-- **P2′ · The diagonal class exists.** Just one instance of comprehension. -/
def DiagonalClass (S : Structure) : Prop := S.IsClass (diagonal S)

/-! ## The argument -/

/-- **The paradox, from the diagonal class alone.** Fine-grainedness and the existence of
the diagonal class are inconsistent. Constructive. -/
theorem paradox_from_diagonal (S : Structure) (fg : FineGrained S) (dc : DiagonalClass S) :
    False := by
  have notIn : ¬ diagonal S (S.allTrue (diagonal S)) := by
    intro hin
    obtain ⟨C, hC, heq, hnot⟩ := hin
    have hDC : diagonal S = C := fg (diagonal S) C dc hC heq
    exact hnot ((congrFun hDC (S.allTrue (diagonal S))).mp ⟨C, hC, heq, hnot⟩)
  exact notIn ⟨diagonal S, dc, rfl, notIn⟩

/-- **The paradox.** Fine-grained propositions and unrestricted comprehension are
inconsistent. Constructive. -/
theorem paradox (S : Structure) (fg : FineGrained S) (comp : Comprehension S) : False :=
  paradox_from_diagonal S fg (comp (diagonal S))

/-! ## Countermodels -/

/-- Coarse-grained propositions: Lean's own `Prop`, where logically equivalent
propositions are identical. -/
abbrev coarseModel : Structure where
  Prp := Prop
  IsClass := fun _ => True
  allTrue := fun C => ∀ p, C p → p

/-- **Drop fine-grainedness.** With coarse-grained propositions every condition is a class,
and fine-grainedness fails: the empty class and the class containing just `True` yield the
same proposition. -/
theorem model_coarse :
    Comprehension coarseModel ∧ DiagonalClass coarseModel ∧ ¬ FineGrained coarseModel := by
  refine ⟨fun _ => trivial, trivial, ?_⟩
  intro fg
  have h : (fun _ => False) = (fun p : Prop => p = True) :=
    fg (fun _ => False) (fun p => p = True) trivial trivial
      (propext ⟨fun _ p hp => of_eq_true hp, fun _ _ hp => False.elim hp⟩)
  exact (congrFun h True).mpr rfl

/-- A toy model in which only one class exists: the class of all propositions. -/
abbrev restrictedModel : Structure where
  Prp := Unit
  IsClass := fun C => C = fun _ => True
  allTrue := fun _ => ()

/-- **Restrict the classes.** Fine-grainedness holds when only some conditions determine
classes; comprehension fails, and the diagonal class does not exist. (Russell's own
response restricted classes through the ramified theory of types; this toy model shows
only the logical point.) -/
theorem model_restricted :
    FineGrained restrictedModel ∧ ¬ Comprehension restrictedModel ∧
      ¬ DiagonalClass restrictedModel := by
  refine ⟨?_, ?_, ?_⟩
  · intro C D hC hD _
    exact Eq.trans hC (Eq.symm hD)
  · intro comp
    have h : (fun (_ : Unit) => False) = fun _ => True := comp (fun _ => False)
    exact (congrFun h ()).mpr trivial
  · intro hdc
    have h : diagonal restrictedModel = fun _ => True := hdc
    have hin : diagonal restrictedModel () := (congrFun h ()).mpr trivial
    obtain ⟨C, hC, _, hnot⟩ := hin
    have hC' : C = fun _ => True := hC
    exact hnot ((congrFun hC' ()).mpr trivial)

/-- Declarations reported on the site. -/
def audited : List Lean.Name :=
  [``FineGrained, ``Comprehension, ``DiagonalClass,
   ``paradox, ``paradox_from_diagonal, ``model_coarse, ``model_restricted]

end PhilosophyInLean.RussellMyhill
