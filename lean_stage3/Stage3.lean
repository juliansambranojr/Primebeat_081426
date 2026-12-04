/-
Stage3 — scaffold and weld check. Entry 118's step 1.

THE WELD, STATED LOUDLY. This package lives on toolchain v4.32.2 with
PrimeNumberTheoremAnd (pinned rev 47fa486) and its Mathlib v4.32.2; the
bench's lean/ lives on v4.28.0. Results here compose with the bench's
arrow (Expansion.tableFrom_ne_zero_of_li, Schoenfeld.window_of_global) BY
STATEMENT IDENTITY ONLY: `StmtSchoenfeldWindow` below is a character-level
copy of lean/Nonvanishing.lean's definition, and utilities/check_weld.py
diffs the two texts so drift breaks a gate. The kernel does not check the
weld until the toolchains converge. Every claim published from this
package carries that caveat.

What this file forces the build to elaborate, as existence checks:
  - Mathlib's `RiemannHypothesis` (the hRH leaf)
  - `riemannZeta.Riemann_vonMangoldt_bound` (the hNT leaf, explicit
    constants — Rosser Th. 19 shape; its proof is IEANTN's open sorry)
  - `Backlund.zetaCounting_crude_majorant` (sorry-free, unconditional,
    exponent 3/2 — recorded as insufficient for the census by O68's
    x^(2/3) check; kept as machinery evidence)

Every module in Stage3/ is imported below, so `import Stage3` elaborates
the whole package independently of the lakefile glob (23 modules as of
2026-09-01; the root had named 9 of 21 that morning). The θ-dial:
Abscissa, ThetaLine, ThetaPull, ThetaPsi, ThetaPi, ThetaConverse (notes
entries 285–293). `psi_weak_of_theta` gives |ψ(X)−X| ≤ C·X^θ·log³X from a
zero-free half-plane re > θ, θ ∈ [1/2, 1), and
`schoenfeldWeakTheta_of_zeroFree` carries it to |π−Li| ≤ C·x^θ·log²x,
the census gate's shape (entry 277). `zeroFreeRight_of_psiWeakTheta` is
the converse for every θ: a ψ-bound at exponent θ forces ζ ≠ 0 on
re s > θ, so `zeroFreeRight_iff_psiWeakTheta` makes the two abscissae one
number on [1/2, 1).
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import PrimeNumberTheoremAnd.Backlund.ZeroCountCrude
import PrimeNumberTheoremAnd.IEANTN.ZetaDefinitions
import Stage3.Statement
import Stage3.PsiToPi
import Stage3.ZeroSum
import Stage3.Assembly
import Stage3.LandauWindow
import Stage3.LandauMellin
import Stage3.LandauMellinG
import Stage3.LandauCrude
import Stage3.LandauChebyshev
import Stage3.LandauKernel
import Stage3.LandauTaylor
import Stage3.LandauTail
import Stage3.LandauTrig
import Stage3.LandauPoleLocal
import Stage3.LandauPoleSub
import Stage3.LandauPoleDisc
import Stage3.LandauPrimeSide
import Stage3.LandauZeroSide
import Stage3.LandauRates
import Stage3.LandauCriterion
import Stage3.JointWindowDial
import Stage3.JointSymbol
import Stage3.JointDialGate
import Stage3.WeilDetect
import Stage3.WeilBridgeLeaf
import Stage3.BoxFinite
import Stage3.IndicatorContDiff
import Stage3.WeilWindow
import Stage3.WeilTransform
import Stage3.WeilLobe
import Stage3.WeilBackground
import Stage3.WeilBands
import Stage3.WeilTiles
import Stage3.WeilSeries
import Stage3.WeilOnLine
import Stage3.WeilOffLine
import Stage3.WeilPower
import Stage3.WeilOddPower
import Stage3.WeilPowerBounds
import Stage3.WeilPowerBackground
import Stage3.WeilPowerGauss
import Stage3.WeilPowerBands
import Stage3.WeilPowerOnLine
import Stage3.WeilPowerCompare
import Stage3.WeilPowerSelect
import Stage3.WeilPowerSharp
import Stage3.WeilPowerPhase
import Stage3.WeilPowerTail
import Stage3.WeilPowerSigma
import Stage3.WeilPowerGeom
import Stage3.WeilPowerGeomGen
import Stage3.WeilPowerShell
import Stage3.WeilPowerNear
import Stage3.WeilPowerClean
import Stage3.WeilPowerCount
import Stage3.WeilPowerBridge
import Stage3.WeilPowerAssembly
import Stage3.ArgLegs
import Stage3.ReZetaCount
import Stage3.ArgCount
import Stage3.RvMCrude
import Stage3.Stirling
import Stage3.ArgCrude
import Stage3.LineBound
import Stage3.JensenCount
import Stage3.Abscissa
import Stage3.ExplicitBump
import Stage3.ArgIdentity
import Stage3.ThetaLine
import Stage3.ThetaPull
import Stage3.ThetaPsi
import Stage3.ThetaPi
import Stage3.ThetaConverse
import Stage3.EdgeBound
import Stage3.Glue
import Stage3.PerronKernel
import Stage3.VonKochScaffold
import Stage3.ZetaGrowth
import Stage3.ContourShift
import Stage3.AssemblyFloor
import Stage3.GlueFloor
import Stage3.JointFloorGate
import Stage3.RowLeaves
import Stage3.RealSegment
import Stage3.RouteGate
import Stage3.BoxBounds
import Stage3.LowCount
import Stage3.LowEdge
import Stage3.EdgeNum
import Stage3.GlueNum
import Stage3.RouteNum
import Stage3.GateEval
import Stage3.TableRoute
import Stage3.TableDepths
import Stage3.CellZeros
import Stage3.CellModes
import Stage3.PiToPsi
import Stage3.CellResidual
import Stage3.TableLower
import Stage3.TableLandauPi
import Stage3.TablePiR
import Stage3.TableLogZeta
import Stage3.TableFinMellin
import Stage3.TableLiMellin
import Stage3.TableLiPart
import Stage3.TableMellinHolo
import Stage3.TableHMellin
import Stage3.TablePhi
import Stage3.TableLandauLemma
import Stage3.TableLandauClose
import Stage3.TableSplit
import Stage3.BandMargin
import Stage3.BandTrunc
import Stage3.BandPolar
import Stage3.BandPoint18
import Stage3.BandExtrema
import Stage3.BandAligned
import Stage3.BandPoints
import Stage3.BandEnds
import Stage3.BandTop
import Stage3.BandLow
import Stage3.AliasClass
import Stage3.LadderFading
import Stage3.LadderMean
import Stage3.StencilWeil
import Stage3.WobbleCount
import Stage3.MirrorArea
import Stage3.FiniteOffLine
import Stage3.CellBdiff
import Stage3.CellRows
import Stage3.PiZeros
import Stage3.PiRemainder
import Stage3.FiniteOffLinePi
import Stage3.DirichletMean
import Stage3.Mollified
import Stage3.ZetaEM
import Stage3.DirichletMeanW
import Stage3.MollifiedMean
import Stage3.SquareMean
import Stage3.ZeroSquares
import Stage3.ZeroDensity
import Stage3.ZeroSummable
import Stage3.AttainedPi
import Stage3.ExplicitLeft
import Stage3.LeftKernel
import Stage3.LeftSmooth
import Stage3.CellFixedRow
import Stage3.PiFixedRow
import Stage3.PerronTwo
import Stage3.ExplicitTwo
import Stage3.FixedRowTwo
import Stage3.FilterLadder
import Stage3.FilterAttained
import Stage3.FilterAccum
import Stage3.CountModes
import Stage3.CountReduction
import Stage3.CountEuler
import Stage3.ClosedLoopJoin
import Stage3.SpiralLink
import Stage3.ClosedLoopChain
import Stage3.OneChain
import Stage3.RunTheorems
import Stage3.SieveExact
import Stage3.SieveResidual
import Stage3.StepsPole
import Stage3.StepsPeak
import Stage3.HalfSieve
import Stage3.SelfBound
import Stage3.StepsRate
import Stage3.BandJoin
import Stage3.RateBelow
import Stage3.CompositeSplit
import Stage3.Compression
import Stage3.StepsBelow
import Stage3.ShareLink
import Stage3.Saddle
import Stage3.WholeChain
import Stage3.HolyChannel
import Stage3.Readings
import Stage3.SieveIdem
import Stage3.NoHoles
import Stage3.PerfectFit
import Stage3.Doubling
import Stage3.Target
import Stage3.TargetTransfer
import Stage3.WindowsOfRH
import Stage3.PsiLogSaving
import Stage3.PsiTail
import Stage3.GLogSaving
import Stage3.ResidueRoute
import Stage3.LadderAssembly
import Stage3.ReachRoute
import Stage3.HardyZ
import Stage3.LineCount
import Stage3.Littlewood
import Stage3.LevinsonLine
import Stage3.LevinsonArg
import Stage3.LevinsonTurn
import Stage3.LevinsonSize
import Stage3.LevinsonEdge
import Stage3.LevinsonCount
import Stage3.LevinsonRight
import Stage3.LevinsonMollEdge
import Stage3.LevinsonAvoid
import Stage3.LevinsonWindow
import Stage3.LevinsonMultiple
import Stage3.ApproxFE
import Stage3.ApproxShift
import Stage3.ApproxBounds
import Stage3.ApproxDeriv
import Stage3.TwistedMoment
import Stage3.ApproxDerivAll
import Stage3.OffDiagClose
import Stage3.Diagonal
import Stage3.DiagMainStmt
import Stage3.DiagonalO
import Stage3.DiagMainMu
import Stage3.DiagMain
import Stage3.SwapX
import Stage3.SdiagLead
import Stage3.StirlingX
import Stage3.Arith
import Stage3.Lemma3
import Stage3.Operator
import Stage3.LevinsonWindowNear
import Stage3.Unsmooth
import Stage3.FloorConst
import Stage3.FloorStep
import Stage3.FloorSum
import Stage3.Defect
import Stage3.FloorLong
import Stage3.OperatorQ
import Stage3.ConreyCount
import Stage3.DigammaBound
import Stage3.MeanQ
import Stage3.GrRatio
import Stage3.FloorConstQ
import Stage3.FloorQ
import Stage3.Turing
import Stage3.TuringLWHoriz
import Stage3.TuringLWSplit
import Stage3.TuringLW
import Stage3.DiagLong
import Stage3.SignData
import Stage3.LittlewoodSharp
import Stage3.StirlingSeries
import Stage3.TuringSlope
import Stage3.BasinChain
import Stage3.PNTWeld
import Stage3.GateAll
import Stage3.Stirling2
import Stage3.RvMSharp
import Stage3.RouteSharp
import Stage3.PsiToPiSharp
import Stage3.RouteTight
import Stage3.ZeroInherit
import Stage3.RoundSquare
import Stage3.RoundPeriod
import Stage3.RowsHalfPlane
import Stage3.RowTower
import Stage3.ForceCap
import Stage3.RowRecursion
import Stage3.ChainHalfZeros
import Stage3.BandAssembly
import Stage3.PrimeFloor
import Stage3.BandConverse

namespace Stage3

#check (RiemannHypothesis : Prop)
#check @riemannZeta.Riemann_vonMangoldt_bound
#check @Backlund.zetaCounting_crude_majorant

end Stage3
