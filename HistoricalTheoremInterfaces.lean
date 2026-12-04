import IncompletenessReal.Basic

/-- The shared object-language interface needed to state the selected
historical metatheorems without identifying any of them with SaySo. The
computational and arithmetic-base fields below are obligations for a concrete
source theory to discharge. -/
structure ArithmetizedTheory where
  Sentence : Type
  OneVariableFormula : Type
  negation : Sentence -> Sentence
  provable : Sentence -> Prop
  standardTruth : Sentence -> Prop
  code : Sentence -> Nat
  code_injective : Function.Injective code
  numeralInstance : OneVariableFormula -> Nat -> Sentence
  universalClosure : OneVariableFormula -> Sentence
  ArithmeticTruthCandidate : Type
  evaluatesArithmeticTruthCandidate : ArithmeticTruthCandidate -> Nat -> Prop
  sufficientArithmeticBase : Prop
  derivabilityConditions : Prop
  arithmeticLanguageIsEncoded : Prop
  standardModelIsEncoded : Prop
  truthCandidatesAreArithmetical : Prop
  standardArithmeticFragmentRole : Prop

/-- A source theory supplies a proof enumeration when every theorem occurs at
some natural-number index of its enumerator. A concrete historical encoding
must provide a computational implementation of this enumerator. -/
def arithmetizedTheoryHasProofEnumeration
    (theory : ArithmetizedTheory) : Prop :=
  ∃ enumerate : Nat -> Option theory.Sentence,
    ∀ sentence : theory.Sentence,
      theory.provable sentence ↔
        ∃ proofCode : Nat, enumerate proofCode = some sentence

/-- Syntactic consistency of the theory's own provability relation. -/
def arithmetizedTheoryConsistent (theory : ArithmetizedTheory) : Prop :=
  ∀ sentence : theory.Sentence,
    ¬ (theory.provable sentence ∧
      theory.provable (theory.negation sentence))

/-- The shared syntactic incompleteness conclusion used by the original and
Rosser forms of Goedel's first incompleteness theorem. -/
def arithmetizedTheoryIncomplete (theory : ArithmetizedTheory) : Prop :=
  ∃ sentence : theory.Sentence,
    ¬ theory.provable sentence ∧
      ¬ theory.provable (theory.negation sentence)

/-- The omega-consistency condition in terms of numeral instances and a
universal closure supplied by the source theory's own syntax. -/
def arithmetizedTheoryOmegaConsistent (theory : ArithmetizedTheory) : Prop :=
  arithmetizedTheoryConsistent theory ∧
    ∀ template : theory.OneVariableFormula,
      (∀ numeral : Nat,
        theory.provable (theory.numeralInstance template numeral)) →
      ¬ theory.provable
        (theory.negation (theory.universalClosure template))

/-- The source-level obligations for the original omega-consistency form of
Goedel's first incompleteness theorem. The concrete effectivity and arithmetic
base encodings are retained as explicit bridge obligations. -/
structure GodelOriginalFirstHypotheses (theory : ArithmetizedTheory) : Prop where
  proof_enumeration : arithmetizedTheoryHasProofEnumeration theory
  extends_sufficient_arithmetic : theory.sufficientArithmeticBase
  omega_consistent : arithmetizedTheoryOmegaConsistent theory

/-- The source-level obligations for the Rosser strengthening: consistency
replaces omega consistency, while effective presentation and arithmetic
strength remain required. -/
structure GodelRosserFirstHypotheses (theory : ArithmetizedTheory) : Prop where
  proof_enumeration : arithmetizedTheoryHasProofEnumeration theory
  extends_sufficient_arithmetic : theory.sufficientArithmeticBase
  consistent : arithmetizedTheoryConsistent theory

/-- The selected original form, stated as a Lean proposition. Its proof is a
separate metatheory artifact, not an assumption of the SaySo development. -/
def GodelOriginalFirstIncompletenessStatement : Prop :=
  ∀ theory : ArithmetizedTheory,
    GodelOriginalFirstHypotheses theory →
      arithmetizedTheoryIncomplete theory

/-- The selected Rosser form, stated as a Lean proposition. -/
def GodelRosserFirstIncompletenessStatement : Prop :=
  ∀ theory : ArithmetizedTheory,
    GodelRosserFirstHypotheses theory →
      arithmetizedTheoryIncomplete theory

/-- The source-level obligations for Goedel's second incompleteness theorem.
The consistency sentence and derivability conditions must be instantiated by a
concrete arithmetized proof theory before the statement can be proved. -/
structure GodelSecondHypotheses (theory : ArithmetizedTheory) where
  proof_enumeration : arithmetizedTheoryHasProofEnumeration theory
  extends_sufficient_arithmetic : theory.sufficientArithmeticBase
  consistent : arithmetizedTheoryConsistent theory
  derivability_conditions : theory.derivabilityConditions
  consistency_sentence : theory.Sentence
  consistency_sentence_is_correct :
    theory.standardTruth consistency_sentence ↔
      arithmetizedTheoryConsistent theory

/-- The selected second incompleteness form, stated using the source theory's
own consistency sentence. -/
def GodelSecondIncompletenessStatement : Prop :=
  ∀ theory : ArithmetizedTheory,
    ∀ hypotheses : GodelSecondHypotheses theory,
      ¬ theory.provable hypotheses.consistency_sentence

/-- A candidate arithmetical truth definition is adequate exactly when it
agrees with the source theory's standard truth relation on every encoded
sentence. -/
def arithmeticTruthCandidateDefinesStandardTruth
    (theory : ArithmetizedTheory)
    (candidate : theory.ArithmeticTruthCandidate) : Prop :=
  ∀ sentence : theory.Sentence,
    theory.evaluatesArithmeticTruthCandidate candidate (theory.code sentence) ↔
      theory.standardTruth sentence

/-- The source-level obligations for Tarski's undefinability theorem. The
candidate type represents one-free-variable formulas of the arithmetic
language, while the remaining fields identify the intended coding and
standard-model interpretation. -/
structure TarskiUndefinabilityHypotheses (theory : ArithmetizedTheory) : Prop where
  arithmetic_language_is_encoded : theory.arithmeticLanguageIsEncoded
  standard_model_is_encoded : theory.standardModelIsEncoded
  truth_candidates_are_arithmetical : theory.truthCandidatesAreArithmetical

/-- The selected Tarski form: no arithmetical candidate defines standard truth
for every encoded sentence. -/
def TarskiUndefinabilityStatement : Prop :=
  ∀ theory : ArithmetizedTheory,
    TarskiUndefinabilityHypotheses theory →
      ¬ ∃ candidate : theory.ArithmeticTruthCandidate,
        arithmeticTruthCandidateDefinesStandardTruth theory candidate

/-- A named source theorem can be valid for its own arithmetized theory while
an additional claim transfers its conclusion to unified SaySo. That latter
claim is precisely the hidden-premise application already refuted in the
radial model. -/
structure HistoricalFragmentConclusionApplication
    (theory : ArithmetizedTheory)
    (fragmentConclusion unifiedConclusion : Prop) : Prop where
  source_theory_has_standard_fragment_role :
    theory.standardArithmeticFragmentRole
  conclusion_holds_on_source_fragment : fragmentConclusion
  scope_transfer :
    StandardFragmentConclusionAppliedToUnifiedSaySo
      fragmentConclusion unifiedConclusion

/-- The hidden-premise critique is generic: it does not need to deny the
source theorem's conclusion in order to refute its claimed scope transfer. -/
theorem historical_fragment_conclusion_application_refuted
    (theory : ArithmetizedTheory)
    (fragmentConclusion unifiedConclusion : Prop) :
    ¬ HistoricalFragmentConclusionApplication
      theory fragmentConclusion unifiedConclusion := by
  intro application
  exact standard_fragment_conclusion_cannot_be_certified_as_unified_decision
    fragmentConclusion unifiedConclusion application.scope_transfer

/-- Any application of an original Goedel-I incompleteness conclusion to a
unified SaySo conclusion is blocked by the refuted projection-decision
premise, independently of whether that source conclusion has been proved. -/
theorem godel_original_fragment_conclusion_cannot_decide_unified_say_so
    (theory : ArithmetizedTheory)
    (unifiedConclusion : Prop) :
    ¬ StandardFragmentConclusionAppliedToUnifiedSaySo
      (arithmetizedTheoryIncomplete theory) unifiedConclusion :=
  standard_fragment_conclusion_cannot_be_certified_as_unified_decision
    (arithmetizedTheoryIncomplete theory) unifiedConclusion

/-- The same scope obstruction applies to a Rosser-form incompleteness
conclusion. -/
theorem godel_rosser_fragment_conclusion_cannot_decide_unified_say_so
    (theory : ArithmetizedTheory)
    (unifiedConclusion : Prop) :
    ¬ StandardFragmentConclusionAppliedToUnifiedSaySo
      (arithmetizedTheoryIncomplete theory) unifiedConclusion :=
  standard_fragment_conclusion_cannot_be_certified_as_unified_decision
    (arithmetizedTheoryIncomplete theory) unifiedConclusion

/-- The same scope obstruction applies to a second-incompleteness conclusion
about a source theory's designated consistency sentence. -/
theorem godel_second_fragment_conclusion_cannot_decide_unified_say_so
    (theory : ArithmetizedTheory)
    (hypotheses : GodelSecondHypotheses theory)
    (unifiedConclusion : Prop) :
    ¬ StandardFragmentConclusionAppliedToUnifiedSaySo
      (¬ theory.provable hypotheses.consistency_sentence) unifiedConclusion :=
  standard_fragment_conclusion_cannot_be_certified_as_unified_decision
    (¬ theory.provable hypotheses.consistency_sentence) unifiedConclusion

/-- The same scope obstruction applies to a Tarski undefinability conclusion. -/
theorem tarski_fragment_conclusion_cannot_decide_unified_say_so
    (theory : ArithmetizedTheory)
    (unifiedConclusion : Prop) :
    ¬ StandardFragmentConclusionAppliedToUnifiedSaySo
      (¬ ∃ candidate : theory.ArithmeticTruthCandidate,
        arithmeticTruthCandidateDefinesStandardTruth theory candidate)
      unifiedConclusion :=
  standard_fragment_conclusion_cannot_be_certified_as_unified_decision
    (¬ ∃ candidate : theory.ArithmeticTruthCandidate,
      arithmeticTruthCandidateDefinesStandardTruth theory candidate)
    unifiedConclusion

/-- The four named source interfaces have different fragment conclusions, but
each proposed application to unified SaySo requires the same refuted
projection-decision premise. This package does not negate a historical theorem
within its own source theory; it refutes each proposed transfer of scope. -/
def FourHistoricalScopeTransferApplicationsRefuted : Prop :=
  (∀ (theory : ArithmetizedTheory) (unifiedConclusion : Prop),
      ¬ StandardFragmentConclusionAppliedToUnifiedSaySo
        (arithmetizedTheoryIncomplete theory) unifiedConclusion) ∧
    (∀ (theory : ArithmetizedTheory) (unifiedConclusion : Prop),
      ¬ StandardFragmentConclusionAppliedToUnifiedSaySo
        (arithmetizedTheoryIncomplete theory) unifiedConclusion) ∧
    (∀ (theory : ArithmetizedTheory)
      (hypotheses : GodelSecondHypotheses theory)
      (unifiedConclusion : Prop),
      ¬ StandardFragmentConclusionAppliedToUnifiedSaySo
        (¬ theory.provable hypotheses.consistency_sentence) unifiedConclusion) ∧
    (∀ (theory : ArithmetizedTheory) (unifiedConclusion : Prop),
      ¬ StandardFragmentConclusionAppliedToUnifiedSaySo
        (¬ ∃ candidate : theory.ArithmeticTruthCandidate,
          arithmeticTruthCandidateDefinesStandardTruth theory candidate)
        unifiedConclusion)

theorem four_historical_scope_transfer_applications_refuted :
    FourHistoricalScopeTransferApplicationsRefuted := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro theory unifiedConclusion
    exact godel_original_fragment_conclusion_cannot_decide_unified_say_so
      theory unifiedConclusion
  · intro theory unifiedConclusion
    exact godel_rosser_fragment_conclusion_cannot_decide_unified_say_so
      theory unifiedConclusion
  · intro theory hypotheses unifiedConclusion
    exact godel_second_fragment_conclusion_cannot_decide_unified_say_so
      theory hypotheses unifiedConclusion
  · intro theory unifiedConclusion
    exact tarski_fragment_conclusion_cannot_decide_unified_say_so
      theory unifiedConclusion

/-- A finite, decidable witness against the hidden scope-transfer premise used
to apply a Standard Arithmetic fragment conclusion to unified SaySo. It shows
that subtraction shorthand erases the original conjunction order, while the
distinct `(-2) & (+1) = -1` case receives its correct `1 - 2 = -1` spelling.
This does not compute a historical incompleteness theorem; it computes the
syntax-loss witness required by the hidden-premise critique. -/
def godelFirstHiddenScopeCounterexample : Prop :=
  SaySoRadialVectorArithmetic positiveTwoConjoinedWithNegativeOne ∧
    SaySoRadialVectorArithmetic negativeOneConjoinedWithPositiveTwo ∧
    positiveTwoConjoinedWithNegativeOne ≠ negativeOneConjoinedWithPositiveTwo ∧
    standardSubtractionShorthandProjection positiveTwoConjoinedWithNegativeOne =
      standardSubtractionShorthandProjection negativeOneConjoinedWithPositiveTwo ∧
    SaySoRadialVectorArithmetic negativeTwoConjoinedWithPositiveOne ∧
    standardSubtractionShorthandProjection negativeTwoConjoinedWithPositiveOne =
      some (.subtraction 1 2 (-1))

/-- The executable form of the finite hidden-premise counterexample. Each
conjunct is a closed equality, so this computation does not require a global
decidability instance for the higher-level theorem predicates. -/
def godelFirstHiddenScopeCounterexampleComputes : Bool :=
  decide (resourceConjunction (.positive 2) (.negative 1) = .positive 1) &&
    decide (resourceConjunction (.negative 1) (.positive 2) = .positive 1) &&
    decide (positiveTwoConjoinedWithNegativeOne ≠
      negativeOneConjoinedWithPositiveTwo) &&
    decide (standardSubtractionShorthandProjection
      positiveTwoConjoinedWithNegativeOne =
      standardSubtractionShorthandProjection negativeOneConjoinedWithPositiveTwo) &&
    decide (resourceConjunction (.negative 2) (.positive 1) = .negative 1) &&
    decide (standardSubtractionShorthandProjection
      negativeTwoConjoinedWithPositiveOne = some (.subtraction 1 2 (-1)))

/-- Every named application below requires the same finite, refuted
projection-decision bridge. These Boolean values compute that bridge failure,
not the truth or falsity of a historical theorem in its own source theory. -/
def godelOriginalFirstScopeTransferWitnessComputes : Bool :=
  godelFirstHiddenScopeCounterexampleComputes

def godelRosserFirstScopeTransferWitnessComputes : Bool :=
  godelFirstHiddenScopeCounterexampleComputes

def godelSecondScopeTransferWitnessComputes : Bool :=
  godelFirstHiddenScopeCounterexampleComputes

def tarskiUndefinabilityScopeTransferWitnessComputes : Bool :=
  godelFirstHiddenScopeCounterexampleComputes

def fourHistoricalScopeTransferWitnessesCompute : Bool :=
  godelOriginalFirstScopeTransferWitnessComputes &&
    godelRosserFirstScopeTransferWitnessComputes &&
    godelSecondScopeTransferWitnessComputes &&
    tarskiUndefinabilityScopeTransferWitnessComputes

/-- The two concrete SaySo equations and their standard-projection images
reduce to the stated counterexample. -/
theorem godel_first_hidden_scope_counterexample :
    godelFirstHiddenScopeCounterexample := by
  exact ⟨standard_subtraction_shorthand_loses_conjunction_order.1,
    standard_subtraction_shorthand_loses_conjunction_order.2.1,
    standard_subtraction_shorthand_loses_conjunction_order.2.2.1,
    standard_subtraction_shorthand_loses_conjunction_order.2.2.2,
    standard_projection_erases_operational_orientation.2.1,
    opposed_orientation_has_correct_signed_shorthands.2.2.2⟩

/-- Lean evaluates the finite counterexample to `true`. The generic theorem
then lifts this computed witness to refutation of the hidden decision premise. -/
theorem godel_first_hidden_scope_counterexample_computes :
    godelFirstHiddenScopeCounterexampleComputes = true := by
  rfl

theorem four_historical_scope_transfer_witnesses_compute :
    fourHistoricalScopeTransferWitnessesCompute = true := by
  rfl

theorem godel_first_hidden_scope_decision_premise_refuted :
    ¬ StandardFragmentHiddenDecisionPremise :=
  standard_fragment_hidden_decision_premise_refuted
