module

import all IIR
import all IIR.AdmissibleModel.BaseRules
import all IIR.AdmissibleModel.Bound
import all IIR.AdmissibleModel.Closure
import all IIR.AdmissibleModel.Elimination
import all IIR.AdmissibleModel.Embedding
import all IIR.AdmissibleModel.ExtraLevels
import all IIR.AdmissibleModel.Readback
import all IIR.AdmissibleModel.Realizers
import all IIR.Arithmetization.Certificates
import all IIR.Arithmetization.Completeness
import all IIR.Arithmetization.Consistency
import all IIR.Arithmetization.Derivations
import all IIR.Arithmetization.Diagonal
import all IIR.Arithmetization.Histories
import all IIR.Arithmetization.Inside
import all IIR.Arithmetization.Interpretation
import all IIR.Arithmetization.Numbering
import all IIR.Arithmetization.OriginalRules
import all IIR.Arithmetization.Parameters
import all IIR.Arithmetization.ProofTrees
import all IIR.Arithmetization.Provability
import all IIR.Arithmetization.Recoding
import all IIR.Arithmetization.Schemes
import all IIR.Arithmetization.Sequences
import all IIR.Arithmetization.Uniformity
import all IIR.Audit.Admissibility
import all IIR.Audit.Comparison
import all IIR.Audit.Elimination
import all IIR.Audit.Height
import all IIR.Audit.Layers
import all IIR.Audit.Rules
import all IIR.Audit.Separations
import all IIR.Audit.Signatures
import all IIR.Beth.Semantics
import all IIR.Beth.Substitution
import all IIR.Bounds.ChargedLevels
import all IIR.Bounds.Comparison
import all IIR.Bounds.Consequences
import all IIR.Bounds.Examples
import all IIR.Bounds.HeadMeasure
import all IIR.Bounds.Height
import all IIR.Bounds.LocalSoundness
import all IIR.Bounds.Observations
import all IIR.Calculus.Arithmetic
import all IIR.Calculus.Coverage
import all IIR.Calculus.Judgments
import all IIR.Calculus.Language
import all IIR.Calibration.Arithmetic
import all IIR.Calibration.FixedTables
import all IIR.Calibration.Foundation
import all IIR.Calibration.FourSentences
import all IIR.Calibration.InitialSegments
import all IIR.Calibration.InternalCertificates
import all IIR.Calibration.NoMahloMember
import all IIR.Calibration.Tails
import all IIR.Consistency.Certificates
import all IIR.Consistency.Markers
import all IIR.Constructible.Absoluteness
import all IIR.Constructible.Admissibility
import all IIR.Constructible.Closure
import all IIR.Constructible.Collection
import all IIR.Constructible.Conservation
import all IIR.Constructible.Reflection
import all IIR.Constructible.Separation
import all IIR.Constructible.Truth
import all IIR.Constructors.BasicTypes
import all IIR.Constructors.Constructors
import all IIR.Constructors.DependentTypes
import all IIR.Constructors.Equality
import all IIR.Constructors.Indexed
import all IIR.Constructors.IndexedAction
import all IIR.Constructors.IndexedElimination
import all IIR.Constructors.IndexedPremises
import all IIR.Constructors.IndexedPrograms
import all IIR.Constructors.IndexedReduction
import all IIR.Constructors.Naturality
import all IIR.Constructors.Ordinary
import all IIR.Constructors.OrdinaryAction
import all IIR.Constructors.OrdinaryElimination
import all IIR.Constructors.OrdinaryPremises
import all IIR.Constructors.OrdinaryPrograms
import all IIR.Constructors.OrdinaryReduction
import all IIR.Constructors.ParameterTypes
import all IIR.Constructors.Substitutions
import all IIR.Cuts.Columns
import all IIR.Cuts.Cost
import all IIR.Cuts.Restriction
import all IIR.Derived.Computation
import all IIR.Derived.Parameters
import all IIR.Derived.TotalSpace
import all IIR.Direct.Equations
import all IIR.Direct.FiniteLists
import all IIR.Direct.Readback
import all IIR.Direct.Reflection
import all IIR.Direct.Stages
import all IIR.Direct.Tuples
import all IIR.Effective.Checking
import all IIR.Effective.Enumeration
import all IIR.Effective.Search
import all IIR.Equiconsistency
import all IIR.Exact
import all IIR.External
import all IIR.Finite
import all IIR.Graded.DefiningEquations
import all IIR.Graded.InductiveSteps
import all IIR.Graded.NaturalActions
import all IIR.Graded.Numbers
import all IIR.Graded.Predecessors
import all IIR.Graded.Query
import all IIR.Graded.Recursion
import all IIR.Graded.RecursiveCalls
import all IIR.Graded.Transport
import all IIR.Graded.Weakening
import all IIR.Height.Calibration
import all IIR.Height.Closure
import all IIR.Height.Corollaries
import all IIR.Height.Exhaustion
import all IIR.Height.FiniteTails
import all IIR.Height.FirstLayer
import all IIR.Height.Levels
import all IIR.Height.NecessaryCosts
import all IIR.Height.Ordinals
import all IIR.Height.Projection
import all IIR.Height.Sharpness
import all IIR.Heights.Coding
import all IIR.Heights.Heights
import all IIR.Heights.InitialSegments
import all IIR.Heights.InnerModels
import all IIR.Heights.Minimum
import all IIR.Heights.NonstandardRegisters
import all IIR.Heights.OrdinalDomain
import all IIR.Heights.Ordinals
import all IIR.Heights.Record
import all IIR.Heights.Reflection
import all IIR.Heights.SingleGraph
import all IIR.Heights.UniformDomain
import all IIR.Induction.Accessibility
import all IIR.Induction.Calculation
import all IIR.Induction.ClosedQueries
import all IIR.Induction.Equations
import all IIR.Induction.NaturalNumbers
import all IIR.Induction.Predecessors
import all IIR.Induction.Recursion
import all IIR.Induction.Transport
import all IIR.Intermediate.Access
import all IIR.Intermediate.InternalTables
import all IIR.Intermediate.Strictness
import all IIR.Interpretation.Certificates
import all IIR.Interpretation.Inclusion
import all IIR.Interpretation.OrdinalTails
import all IIR.Interpretation.Substructures
import all IIR.Interpretation.Transfer
import all IIR.Judgments.Closed
import all IIR.Judgments.Contradiction
import all IIR.Judgments.OpenRules
import all IIR.Judgments.Telescopes
import all IIR.Judgments.WellFormedness
import all IIR.Language.Displayed
import all IIR.Language.Erasure
import all IIR.Layers.Arithmetic
import all IIR.Layers.Calibration
import all IIR.Layers.Conservation
import all IIR.Layers.Cover
import all IIR.Layers.FiniteHeight
import all IIR.Layers.Ranges
import all IIR.Layers.Reduction
import all IIR.Layers.Replay
import all IIR.Layers.Translation
import all IIR.LeastHeight.Action
import all IIR.LeastHeight.Admissibility
import all IIR.LeastHeight.Arithmetic
import all IIR.LeastHeight.Atoms
import all IIR.LeastHeight.Collection
import all IIR.LeastHeight.Computation
import all IIR.LeastHeight.Continuation
import all IIR.LeastHeight.Coverage
import all IIR.LeastHeight.Criterion
import all IIR.LeastHeight.Cut
import all IIR.LeastHeight.Decision
import all IIR.LeastHeight.Derivations
import all IIR.LeastHeight.Enlargement
import all IIR.LeastHeight.Evaluation
import all IIR.LeastHeight.Formulae
import all IIR.LeastHeight.Infinity
import all IIR.LeastHeight.Labels
import all IIR.LeastHeight.Logic
import all IIR.LeastHeight.Membership
import all IIR.LeastHeight.OpenTerms
import all IIR.LeastHeight.Operations
import all IIR.LeastHeight.Output
import all IIR.LeastHeight.Paths
import all IIR.LeastHeight.Persistence
import all IIR.LeastHeight.Preservation
import all IIR.LeastHeight.Products
import all IIR.LeastHeight.ProgramGraphs
import all IIR.LeastHeight.Progress
import all IIR.LeastHeight.Quotation
import all IIR.LeastHeight.Recursion
import all IIR.LeastHeight.Start
import all IIR.LeastHeight.Substitution
import all IIR.LeastHeight.Successors
import all IIR.LeastHeight.Syntax
import all IIR.LeastHeight.Trees
import all IIR.LeastHeight.Truth
import all IIR.LeastHeight.Weakening
import all IIR.LeastHeight.Worlds
import all IIR.Logic.Completeness
import all IIR.Logic.Syntax
import all IIR.MahloStep.Certificates
import all IIR.MahloStep.Challenges
import all IIR.MahloStep.Closure
import all IIR.MahloStep.Collection
import all IIR.MahloStep.CommonDomain
import all IIR.MahloStep.Coverage
import all IIR.MahloStep.Dependency
import all IIR.MahloStep.EarlierDomains
import all IIR.MahloStep.FiniteLists
import all IIR.MahloStep.FreeData
import all IIR.MahloStep.Induction
import all IIR.MahloStep.Infinity
import all IIR.MahloStep.Instances
import all IIR.MahloStep.Invariance
import all IIR.MahloStep.Model
import all IIR.MahloStep.OldDomains
import all IIR.MahloStep.Operators
import all IIR.MahloStep.Order
import all IIR.MahloStep.Parameters
import all IIR.MahloStep.Prefixes
import all IIR.MahloStep.Prerequisites
import all IIR.MahloStep.Preservation
import all IIR.MahloStep.Quantification
import all IIR.MahloStep.Queries
import all IIR.MahloStep.Readback
import all IIR.MahloStep.Realization
import all IIR.MahloStep.Recursion
import all IIR.MahloStep.Relativization
import all IIR.MahloStep.Restriction
import all IIR.MahloStep.Revision
import all IIR.MahloStep.Successors
import all IIR.MahloStep.Tracking
import all IIR.MahloStep.Transfer
import all IIR.MahloStep.Witnesses
import all IIR.Marked.Admissibility
import all IIR.Marked.Arithmetic
import all IIR.Marked.AtomicParameters
import all IIR.Marked.Conservativity
import all IIR.Marked.EmptyDomain
import all IIR.Marked.FiniteTails
import all IIR.Marked.Iteration
import all IIR.Marked.NamedBounds
import all IIR.Marked.Names
import all IIR.Marked.NonstandardIndices
import all IIR.Marked.ParameterGuard
import all IIR.Marked.SingleReflection
import all IIR.Ordinals.OrderTypes
import all IIR.Ordinals.Supremum
import all IIR.Ordinary.Admissibility
import all IIR.Ordinary.Atoms
import all IIR.Ordinary.Branches
import all IIR.Ordinary.Choices
import all IIR.Ordinary.Collection
import all IIR.Ordinary.Comparison
import all IIR.Ordinary.Disjunction
import all IIR.Ordinary.Domains
import all IIR.Ordinary.Existence
import all IIR.Ordinary.Extension
import all IIR.Ordinary.Extensionality
import all IIR.Ordinary.Interpretation
import all IIR.Ordinary.OldParameters
import all IIR.Ordinary.Operations
import all IIR.Ordinary.Parameters
import all IIR.Ordinary.Persistence
import all IIR.Ordinary.Preservation
import all IIR.Ordinary.Quantifiers
import all IIR.Ordinary.Questions
import all IIR.Ordinary.RelativeTruth
import all IIR.Ordinary.Relativization
import all IIR.Ordinary.Separation
import all IIR.Ordinary.Tests
import all IIR.Ordinary.Truth
import all IIR.Ordinary.Types
import all IIR.Ordinary.Widths
import all IIR.Ordinary.Worlds
import all IIR.Paths.AdmissibleTails
import all IIR.Paths.FullOrder
import all IIR.Paths.Induction
import all IIR.Paths.Iteration
import all IIR.Paths.Linearity
import all IIR.Paths.Rank
import all IIR.Paths.Restriction
import all IIR.Paths.Stages
import all IIR.Paths.Thresholds
import all IIR.Paths.Type
import all IIR.Preliminaries
import all IIR.Presentations.Axioms
import all IIR.Presentations.Models
import all IIR.Presentations.Universality
import all IIR.Profiles.AdjacentLevels
import all IIR.Profiles.Consistency
import all IIR.Profiles.Induction
import all IIR.Profiles.Programs
import all IIR.Profiles.Queries
import all IIR.Profiles.Reflection
import all IIR.Profiles.Spectrum
import all IIR.Profiles.Tails
import all IIR.Profiles.Verification
import all IIR.Programs.Accessibility
import all IIR.Programs.Evaluation
import all IIR.Programs.Interpretation
import all IIR.Programs.Operations
import all IIR.Programs.Pairing
import all IIR.Programs.Paths
import all IIR.Programs.Recursion
import all IIR.Programs.Uniqueness
import all IIR.Quotient.Comprehension
import all IIR.Quotient.Functions
import all IIR.Quotient.Judgments
import all IIR.Quotient.Representatives
import all IIR.Quotient.Russell
import all IIR.Quotient.SimultaneousInduction
import all IIR.Quotient.Universes
import all IIR.Recursion.Calculations
import all IIR.Recursion.Compiling
import all IIR.Recursion.Computation
import all IIR.Recursion.Execution
import all IIR.Recursion.Graphs
import all IIR.Recursion.Programs
import all IIR.Recursion.Semantics
import all IIR.ReflectionData.Action
import all IIR.ReflectionData.BoundedQueries
import all IIR.ReflectionData.Components
import all IIR.ReflectionData.Extension
import all IIR.ReflectionData.IndexedOutput
import all IIR.ReflectionData.Iteration
import all IIR.ReflectionData.Merging
import all IIR.ReflectionData.Names
import all IIR.ReflectionData.NaturalTransformation
import all IIR.ReflectionData.NegativeTests
import all IIR.ReflectionData.PlainOutput
import all IIR.ReflectionData.Products
import all IIR.ReflectionData.Program
import all IIR.ReflectionData.RelativeTruth
import all IIR.ReflectionData.Representation
import all IIR.ReflectionData.Support
import all IIR.ReflectionData.Weakening
import all IIR.ReflectionData.Witnesses
import all IIR.ReflectionTruth.BoundedTests
import all IIR.ReflectionTruth.Domains
import all IIR.ReflectionTruth.Extensionality
import all IIR.ReflectionTruth.FormulaCodes
import all IIR.ReflectionTruth.Interpretation
import all IIR.ReflectionTruth.Preservation
import all IIR.ReflectionTruth.Receipt
import all IIR.ReflectionTruth.Relativization
import all IIR.ReflectionTruth.Restriction
import all IIR.ReflectionTruth.Satisfaction
import all IIR.ReflectionTruth.Transitivity
import all IIR.Results.Comparison
import all IIR.Results.Ordinal
import all IIR.Results.Theorems
import all IIR.Rules.ClosedTargets
import all IIR.Rules.Computation
import all IIR.Rules.Ordinary
import all IIR.Rules.Signatures
import all IIR.Search.Admissibility
import all IIR.Search.Atoms
import all IIR.Search.Cut
import all IIR.Search.Eliminators
import all IIR.Search.Expansion
import all IIR.Search.Inheritance
import all IIR.Search.InternalTruth
import all IIR.Search.Monotonicity
import all IIR.Search.Negation
import all IIR.Search.Representation
import all IIR.Search.Sequences
import all IIR.Search.Streams
import all IIR.Search.Valuation
import all IIR.Semantics.DependentTypes
import all IIR.Semantics.Fundamental
import all IIR.Semantics.Machines
import all IIR.Semantics.Stability
import all IIR.Semantics.Substitutions
import all IIR.SetTheory.BoundedTruth
import all IIR.SetTheory.CertificatePaths
import all IIR.SetTheory.Closure
import all IIR.SetTheory.CountableModels
import all IIR.SetTheory.FiniteFragments
import all IIR.SetTheory.FiniteTables
import all IIR.SetTheory.Hierarchy
import all IIR.SetTheory.HornPrograms
import all IIR.SetTheory.NaturalNumbers
import all IIR.SetTheory.Recoding
import all IIR.SetTheory.RecodingLaws
import all IIR.SetTheory.Reflection
import all IIR.SetTheory.RelativeTruth
import all IIR.SetTheory.Satisfaction
import all IIR.SetTheory.StrictIncrease
import all IIR.SetTheory.TestTables
import all IIR.SetTheory.UniformReflection
import all IIR.ShortForm.Counterexample
import all IIR.ShortForm.Syntax
import all IIR.Sites.Admissibility
import all IIR.Sites.Bisimulation
import all IIR.Sites.ChangeOfWorld
import all IIR.Sites.Closure
import all IIR.Sites.Computation
import all IIR.Sites.EmptyElimination
import all IIR.Sites.Equality
import all IIR.Sites.Extension
import all IIR.Sites.Fields
import all IIR.Sites.Forcing
import all IIR.Sites.Formation
import all IIR.Sites.Interpretation
import all IIR.Sites.Membership
import all IIR.Sites.Morphisms
import all IIR.Sites.Operators
import all IIR.Sites.Positions
import all IIR.Sites.Preservation
import all IIR.Sites.Projection
import all IIR.Sites.Queries
import all IIR.Sites.Reflection
import all IIR.Sites.Relations
import all IIR.Sites.Restriction
import all IIR.Sites.Semantics
import all IIR.Sites.Sets
import all IIR.Sites.SmallTrees
import all IIR.Sites.Substitution
import all IIR.Sites.Truth
import all IIR.Sites.Worlds
import all IIR.Spectrum.Calibration
import all IIR.Spectrum.FiniteCosts
import all IIR.Spectrum.FirstCell
import all IIR.Spectrum.FreeSteps
import all IIR.Spectrum.MinimalProofs
import all IIR.Spectrum.SameDerivation
import all IIR.Spectrum.UnrestrictedHeight
import all IIR.Successor.Adequacy
import all IIR.Successor.Admissibility
import all IIR.Successor.Collection
import all IIR.Successor.Correspondence
import all IIR.Successor.Extension
import all IIR.Successor.Inclusions
import all IIR.Successor.Interpretation
import all IIR.Successor.Iteration
import all IIR.Successor.LocalTruth
import all IIR.Successor.Matching
import all IIR.Successor.Membership
import all IIR.Successor.Monotonicity
import all IIR.Successor.Quantifiers
import all IIR.Successor.Restriction
import all IIR.Successor.Transfer
import all IIR.Successor.UnboundedTests
import all IIR.Successor.Worlds
import all IIR.Tests.Answers
import all IIR.Tests.BoundedFormulas
import all IIR.Tests.BoundedTruth
import all IIR.Tests.Choice
import all IIR.Tests.Combination
import all IIR.Tests.Comparison
import all IIR.Tests.Connectives
import all IIR.Tests.Enlargement
import all IIR.Tests.Equality
import all IIR.Tests.Indices
import all IIR.Tests.Interpretation
import all IIR.Tests.Product
import all IIR.Tests.Relativization
import all IIR.Tests.Responses
import all IIR.Tests.Truth
import all IIR.Tight.Branches
import all IIR.Tight.DerivedRules
import all IIR.Tight.Elimination
import all IIR.Tight.Identity
import all IIR.Tight.Images
import all IIR.Tight.IndexedComputation
import all IIR.Tight.IndexedHypotheses
import all IIR.Tight.IndexedMethods
import all IIR.Tight.IndexedOutput
import all IIR.Tight.IndexedSignatures
import all IIR.Tight.Introduction
import all IIR.Tight.Levels
import all IIR.Tight.Matching
import all IIR.Tight.Opening
import all IIR.Tight.OrdinaryComputation
import all IIR.Tight.OrdinaryHypotheses
import all IIR.Tight.OrdinaryMethods
import all IIR.Tight.OrdinaryOutput
import all IIR.Tight.OrdinarySignatures
import all IIR.Tight.SimpleTypes
import all IIR.Tight.Structural
import all IIR.TreeComparison.Extensionality
import all IIR.TreeComparison.Labels
import all IIR.TreeComparison.Readback
import all IIR.TreeComparison.Relation
import all IIR.TreeComparison.Widths
import all IIR.Trees.Branches
import all IIR.Trees.Elimination
import all IIR.Trees.IndexedActions
import all IIR.Trees.Map
import all IIR.Trees.Operators
import all IIR.Trees.Reduction
import all IIR.Trees.Signatures
import all IIR.Uniformity.Boundaries
import all IIR.Universal.Address
import all IIR.Universal.Simulation
import all IIR.UniverseModels.Carriers
import all IIR.UniverseModels.Charts
import all IIR.UniverseModels.Counting
import all IIR.UniverseModels.Interpretation
import all IIR.UniverseModels.Signatures
import all IIR.UniverseModels.Substitution
import all IIR.UniverseModels.Worlds
import all IIR.Upper.Accessibility
import all IIR.Upper.AccessibleSets
import all IIR.Upper.Booleans
import all IIR.Upper.Carriers
import all IIR.Upper.Closure
import all IIR.Upper.Coherence
import all IIR.Upper.Collection
import all IIR.Upper.Computation
import all IIR.Upper.Decoding
import all IIR.Upper.DependentAction
import all IIR.Upper.DependentPairs
import all IIR.Upper.Elimination
import all IIR.Upper.Eliminators
import all IIR.Upper.Epochs
import all IIR.Upper.Equality
import all IIR.Upper.Extension
import all IIR.Upper.External
import all IIR.Upper.FiniteBounds
import all IIR.Upper.FiniteModels
import all IIR.Upper.FoldEquations
import all IIR.Upper.FoldOperators
import all IIR.Upper.Folds
import all IIR.Upper.IndexedSignatures
import all IIR.Upper.InductionHypotheses
import all IIR.Upper.Inputs
import all IIR.Upper.Interpretation
import all IIR.Upper.JudgmentalLaws
import all IIR.Upper.Methods
import all IIR.Upper.NumeralCodes
import all IIR.Upper.NumeralInduction
import all IIR.Upper.OutputEquations
import all IIR.Upper.Outputs
import all IIR.Upper.Payload
import all IIR.Upper.Predecessors
import all IIR.Upper.PrimitiveRecursion
import all IIR.Upper.Realizers
import all IIR.Upper.RecursiveFields
import all IIR.Upper.Reflection
import all IIR.Upper.Relations
import all IIR.Upper.SignatureCases
import all IIR.Upper.SignatureFormation
import all IIR.Upper.Signatures
import all IIR.Upper.Soundness
import all IIR.Upper.Stages
import all IIR.Upper.Syntax
import all IIR.Upper.Uniformity
import all IIR.Upper.Universes
import all IIR.Upper.VisibleObjects
import all IIR.Verification.Axioms
import all IIR.Verification.Blocks
import all IIR.Verification.Embedding
import all IIR.Verification.Horn
import all IIR.Verification.Induction
import all IIR.Verification.InternalModel
import all IIR.Verification.Invariants
import all IIR.Verification.Operations
import all IIR.Verification.Order
import all IIR.Verification.Quantifiers
import all IIR.Verification.Recovery
import all IIR.Verification.Rules
import all IIR.Verification.Search
import all IIR.Verification.Strictness
import all IIR.Verification.Testing
import all IIR.Verification.Transfer
import all IIR.Verification.Truth
import all IIR.Verification.Unpairing
import all IIR.Widths.Closure
import all IIR.Widths.Codes
import all IIR.Widths.EmptyType
import all IIR.Widths.IndexTypes
import all IIR.Widths.Induction
import all IIR.Widths.Sums
meta import Lean.DeclarationRange
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms
meta import Lean.Util.FoldConsts
meta import Lean.Meta.Constructions.CtorIdx
meta import Lean.Compiler.ImplementedByAttr

meta section

/-!
A read-only audit of the environment imported by the paper.
The optional HTML index uses Lean's source ranges, never a text search.
For constants generated by Lean without source ranges we give the module.
-/
set_option autoImplicit false
open Lean Elab Command

private def permitted : Array Name := #[`propext, `Quot.sound, `Classical.choice]

/-- Check all project constants, including those outside the selected roots.

Lean generates executable versions of recursive functions and constructor
indices. We check their parents and types, including the implementation
attribute for indices. No such version may occur in the proof graph.
The graph below follows types and values, not compiler attributes. -/
private def checkClosure (env : Environment) : CommandElabM Unit := do
  let mut todo : List Name := []
  let mut generated := 0
  let mut implementations := 0
  for (n, d) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`IIR).isPrefixOf mod do continue
    if let .axiomInfo _ := d then throwError "project axiom {n}"
    if d.isPartial then
      let .str parent "_unsafe_rec" := n | throwError "partial project declaration {n}"
      let f ← getConstInfo parent
      unless !f.isPartial && !f.isUnsafe && env.getModuleIdxFor? parent == some idx &&
          f.type == d.type && (← findDeclarationRanges? n).isNone do
        throwError "unexpected recursive implementation {n}"
      implementations := implementations + 1
    else if d.isUnsafe then
      let .str parent "_impl" := n | throwError "unsafe project declaration {n}"
      let some ind := isCtorIdxCore? env parent | throwError "unexpected implementation {n}"
      let index ← getConstInfo parent
      unless Compiler.getImplementedBy? env parent == some n && !index.isUnsafe &&
          index.type == d.type && env.getModuleIdxFor? ind.name == some idx do
        throwError "unrecognised constructor-index implementation {n}"
      if (← findDeclarationRanges? n).isSome then
        throwError "source declaration in place of generated implementation {n}"
      generated := generated + 1
    else
      todo := n :: todo
  -- Module interfaces can hide proofs (including those from Init and Std).
  -- Read the complete checked imports for dependency traversal without
  -- changing the elaborator environment or executing module initializers.
  let complete ← importModules #[{ module := `IIR }] {} (level := .private)
  let count := todo.length
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  repeat
    let n :: ns := todo | break
    todo := ns
    if seen.contains n then continue
    seen := seen.insert n
    let some d := complete.find? n
      | throwError "missing body in full audit environment: {n}"
    if d.isUnsafe || d.isPartial then throwError "unsafe or partial dependency {n}"
    if let .axiomInfo _ := d then
      unless permitted.contains n do throwError "unapproved axiom {n}"
      used := used.insert n
    todo := d.getUsedConstantsAsSet.toList ++ todo
  IO.println s!"{count} safe project declarations. Generated implementations outside the proof graph: {generated} indices, {implementations} recursive."
  IO.println s!"{seen.toList.length} declarations in the full closure. Axioms {used.toList}."

run_cmd do
  let env ← getEnv
  checkClosure env
  let input ← IO.FS.readFile "tools/roots.txt"
  let roots := ((input.replace "\r\n" "\n").splitOn "\n" |>.filter (· != "")).map String.toName
  if roots.isEmpty then throwError "the audit has no roots"
  IO.FS.createDirAll "online"
  let output ← IO.FS.Handle.mk "online/declarations.tsv" .write
  let axioms ← IO.FS.Handle.mk "online/axioms.tsv" .write
  let mut reachable : NameSet := {}
  let mut todo := roots
  for n in roots do
    let _ ← getConstInfo n
    let rules ← collectAxioms n
    for rule in rules do
      unless permitted.contains rule do
        throwError "unapproved axiom {rule} at {n}"
    axioms.putStrLn (n.toString ++ "\t" ++ String.intercalate " " (rules.toList.map toString))
  axioms.flush
  repeat
    let n :: ns := todo | break
    todo := ns
    if reachable.contains n then continue
    reachable := reachable.insert n
    let some idx := env.getModuleIdxFor? n | throwError "missing module of {n}"
    let mod := env.header.moduleNames[idx.toNat]!
    if !((`IIR).isPrefixOf mod) then continue
    let d ← getConstInfo n
    if d.isUnsafe then throwError "unsafe dependency {n}"
    todo := d.getUsedConstantsAsSet.toList ++ todo
  for (n, _) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if !((`IIR).isPrefixOf mod) then continue
    let hit := if reachable.contains n then "Y" else "N"
    let some di ← findDeclarationRanges? n | do
      output.putStrLn s!"{mod}\t{n}\t{hit}\t-\t-\t-\t-"
      continue
    let r := di.range
    output.putStrLn s!"{mod}\t{n}\t{hit}\t{r.pos.line}\t{r.pos.column}\t{r.endPos.line}\t{r.endPos.column}"
  output.putStrLn "COMPLETE"
  output.flush
  IO.println s!"All {roots.length} roots passed the axiom audit."
