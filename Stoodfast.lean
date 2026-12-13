/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Dimension
import Stoodfast.Units.Quantity
import Stoodfast.Units.Constants
import Stoodfast.Units.Homogeneity
import Stoodfast.Physics.ODE.FirstOrderLinear
import Stoodfast.Physics.ODE.Conservation
import Stoodfast.Physics.Kinetics.Network
import Stoodfast.Physics.StatMech.FermiDirac
import Stoodfast.Physics.StatMech.FermiDiracLimits
import Stoodfast.Physics.StatMech.Sommerfeld
import Stoodfast.Physics.StatMech.SommerfeldExpansion
import Stoodfast.Physics.Thermodynamics.LinearODE
import Stoodfast.Transport.Boltzmann
import Stoodfast.Transport.Thermoelectrics
import Stoodfast.Transport.ThermoelectricLimits
import Stoodfast.Transport.MassTransfer
import Stoodfast.Transport.MetalLimits
import Stoodfast.Materials.FreeElectronHeatCapacity
import Stoodfast.Physics.Kinetics.MassAction
import Stoodfast.Feasibility.Thermo
import Stoodfast.Feasibility.Fluids
import Stoodfast.Feasibility.Materials
import Stoodfast.Feasibility.Chemistry
import Stoodfast.Feasibility.Biology
import Stoodfast.Feasibility.Biochemistry
import Stoodfast.Feasibility.Medicine
import Stoodfast.Feasibility.EarthScience
import Stoodfast.Bridge.NulliusKernel
import Stoodfast.Bridge.Kernel
import Stoodfast.Physics.StatMech.Canonical
import Stoodfast.Physics.StatMech.Oscillator
import Stoodfast.Physics.StatMech.Planck
import Stoodfast.Physics.StatMech.Paramagnet
import Stoodfast.Physics.StatMech.PhononIntegrals
import Stoodfast.Physics.StatMech.FermiGas
import Stoodfast.Materials.EinsteinSolid
import Stoodfast.Materials.Debye
import Stoodfast.Materials.BlochGruneisen
import Stoodfast.Materials.DebyeWaller
import Stoodfast.Materials.FreeElectronGas
import Stoodfast.Materials.ThomasFermi
import Stoodfast.Materials.BlochSpinWave
import Stoodfast.Physics.Kinetics.ForwardUniqueness
import Stoodfast.Physics.Kinetics.Reversible
import Stoodfast.Physics.Kinetics.SecondOrder
import Stoodfast.Physics.Kinetics.Arrhenius
import Stoodfast.Chemistry.AcidBase
import Stoodfast.Chemistry.BET
import Stoodfast.Chemistry.Bjerrum
import Stoodfast.Chemistry.ButlerVolmer
import Stoodfast.Chemistry.DeLevie
import Stoodfast.Chemistry.DealGrove
import Stoodfast.Chemistry.DebyeHuckel
import Stoodfast.Chemistry.Donnan
import Stoodfast.Chemistry.Electrolyte
import Stoodfast.Chemistry.Grahame
import Stoodfast.Chemistry.Henry
import Stoodfast.Chemistry.Levich
import Stoodfast.Chemistry.MarcusHushChidsey
import Stoodfast.Chemistry.SecondOrderKinetics
import Stoodfast.Chemistry.ShoupSzabo
import Stoodfast.Chemistry.Colligative
import Stoodfast.Chemistry.Electrochemistry
import Stoodfast.Chemistry.Equilibrium
import Stoodfast.Chemistry.FlameTemperature
import Stoodfast.Chemistry.TransitionState
import Stoodfast.Physics.Thermodynamics.GibbsHelmholtz
import Stoodfast.Physics.Thermodynamics.HeatCapacity
import Stoodfast.Physics.Thermodynamics.HeatEngines
import Stoodfast.Physics.Thermodynamics.HeatExchanger
import Stoodfast.Physics.Thermodynamics.HeatTransfer
import Stoodfast.Physics.Thermodynamics.IdealGas
import Stoodfast.Physics.Thermodynamics.PartitionFunctions
import Stoodfast.Physics.Thermodynamics.PhaseEquilibrium
import Stoodfast.Physics.Thermodynamics.RadiativeCooling
import Stoodfast.Physics.Thermodynamics.SlopeLimits
import Stoodfast.Physics.Thermodynamics.VanDerWaals
import Stoodfast.Fields.Nuclear.AlphaDecay
import Stoodfast.Fields.Nuclear.DopplerBroadening
import Stoodfast.Fields.Nuclear.Kinematics
import Stoodfast.Fields.Optics.Amplifiers
import Stoodfast.Fields.Optics.Diffraction
import Stoodfast.Fields.Optics.Dispersion
import Stoodfast.Fields.Optics.Doppler
import Stoodfast.Fields.Optics.Fresnel
import Stoodfast.Fields.Optics.Geometric
import Stoodfast.Fields.Optics.Grating
import Stoodfast.Fields.Optics.GuidedWaves
import Stoodfast.Fields.Optics.Interference
import Stoodfast.Materials.Bands
import Stoodfast.Materials.Magnetism
import Stoodfast.Materials.Phonons
import Stoodfast.Materials.ThinFilm
import Stoodfast.Physics.Superconductivity.BCS
import Stoodfast.Physics.Kinetics.Consecutive
import Stoodfast.Biochemistry.Binding
import Stoodfast.Biochemistry.Buffers
import Stoodfast.Biochemistry.EnzymeKinetics
import Stoodfast.Biochemistry.HardyWeinberg
import Stoodfast.Biochemistry.Membrane
import Stoodfast.Medicine.Logistic
import Stoodfast.Medicine.OralAbsorption
import Stoodfast.Medicine.RepeatedDosing
import Stoodfast.Medicine.SIR
import Stoodfast.Medicine.TwoCompartment
import Stoodfast.Fields.Electromagnetism.Cavity
import Stoodfast.Fields.Electromagnetism.Demag
import Stoodfast.Fields.Electromagnetism.Dielectrics
import Stoodfast.Fields.Electromagnetism.Emission
import Stoodfast.Fields.Electromagnetism.Lines
import Stoodfast.Fields.Electromagnetism.Nagaoka
import Stoodfast.Fields.Electromagnetism.SolenoidFar
import Stoodfast.Fields.Electromagnetism.SpherePlane
import Stoodfast.Fields.Fluids.Airfoil
import Stoodfast.Fields.Fluids.AreaMach
import Stoodfast.Fields.Fluids.Compressible
import Stoodfast.Fields.Fluids.Correlations
import Stoodfast.Fields.Fluids.Fanno
import Stoodfast.Fields.Fluids.OpenChannel
import Stoodfast.Fields.Fluids.Pitot
import Stoodfast.Fields.Fluids.Supersonic
import Stoodfast.Fields.Fluids.ViscousFlows
import Stoodfast.Fields.Fluids.WaterWaves
import Stoodfast.Fields.Geophysics.Theis
import Stoodfast.Physics.Continuum.CircularCouette
import Stoodfast.Physics.Continuum.Hydrostatics
import Stoodfast.Physics.Continuum.IsentropicFlow
import Stoodfast.Physics.Continuum.JumpConditions
import Stoodfast.Physics.Continuum.UnidirectionalFlow
import Stoodfast.Physics.Electromagnetism.Circuits
import Stoodfast.Physics.Electromagnetism.Electrostatics
import Stoodfast.Fields.Astrophysics.Cosmology
import Stoodfast.Fields.Astrophysics.Dimensions
import Stoodfast.Fields.Astrophysics.Lagrange
import Stoodfast.Fields.Astrophysics.Lambert
import Stoodfast.Fields.Astrophysics.Orbits
import Stoodfast.Fields.Astrophysics.Peters
import Stoodfast.Fields.Astrophysics.Relativity
import Stoodfast.Fields.Astrophysics.Stellar
import Stoodfast.Fields.Mechanics.Ballistics
import Stoodfast.Fields.Mechanics.Brachistochrone
import Stoodfast.Fields.Mechanics.Catenary
import Stoodfast.Fields.Mechanics.Contact
import Stoodfast.Fields.Mechanics.CurvedBeam
import Stoodfast.Fields.Mechanics.Dimensions
import Stoodfast.Fields.Mechanics.Drag
import Stoodfast.Fields.Mechanics.Orbits
import Stoodfast.Fields.Mechanics.Oscillators
import Stoodfast.Fields.Mechanics.Rigid
import Stoodfast.Fields.Mechanics.Rockets
import Stoodfast.Fields.Mechanics.Structures
import Stoodfast.Fields.Quantum.Dimensions
import Stoodfast.Fields.Quantum.Hydrogen
import Stoodfast.Fields.Quantum.Scattering
import Stoodfast.Fields.Quantum.Spectra
import Stoodfast.Fields.Quantum.SquareWell
import Stoodfast.Physics.Mechanics.DrivenOscillator
import Stoodfast.Physics.Mechanics.EllipticK
import Stoodfast.Physics.Mechanics.Gravity
import Stoodfast.Physics.Mechanics.Newton
import Stoodfast.Physics.Mechanics.TwoBody
import Stoodfast.Fields.Acoustics.Media
import Stoodfast.Fields.Acoustics.RoomAcoustics
import Stoodfast.Fields.Acoustics.Transmission
import Stoodfast.Fields.Astrophysics.CompactObjects
import Stoodfast.Fields.Astrophysics.Distances
import Stoodfast.Fields.Astrophysics.Flybys
import Stoodfast.Fields.Astrophysics.Halos
import Stoodfast.Fields.Astrophysics.Radiative
import Stoodfast.Fields.Biophysics.Binding
import Stoodfast.Fields.Biophysics.Membrane
import Stoodfast.Fields.Biophysics.Profiles
import Stoodfast.Fields.Chemistry.Asymptotics
import Stoodfast.Fields.Chemistry.Equilibria
import Stoodfast.Fields.Chemistry.RateLaws
import Stoodfast.Fields.Chemistry.Reactors
import Stoodfast.Fields.Chemistry.Thermo
import Stoodfast.Fields.Electrochemistry.DiffusionCurrents
import Stoodfast.Fields.Electrochemistry.Electrolytes
import Stoodfast.Fields.Electrochemistry.Kinetics
import Stoodfast.Fields.Electromagnetism.AxialFields
import Stoodfast.Fields.Electromagnetism.ClosedForms
import Stoodfast.Fields.Electromagnetism.Mixtures
import Stoodfast.Fields.Fluids.DuctFlows
import Stoodfast.Fields.Fluids.JumpRelations
import Stoodfast.Fields.Fluids.OscillatingPlate
import Stoodfast.Fields.Fluids.VortexAndDropLimits
import Stoodfast.Fields.Geophysics.Balances
import Stoodfast.Fields.Geophysics.HeatAndDecay
import Stoodfast.Fields.Materials.CarrierStatistics
import Stoodfast.Fields.Materials.CreepElasticity
import Stoodfast.Fields.Materials.MicrostructureKinetics
import Stoodfast.Fields.Mathematics.Elementary
import Stoodfast.Fields.Mechanics.ExactInversions
import Stoodfast.Fields.Mechanics.RotatingFrame
import Stoodfast.Fields.Mechanics.StressClosedForms
import Stoodfast.Fields.Nuclear.Criticality
import Stoodfast.Fields.Nuclear.DecayChains
import Stoodfast.Fields.Nuclear.FissionPoisons
import Stoodfast.Fields.Nuclear.PhotonKinematics
import Stoodfast.Fields.Optics.InterfacesAndBeams
import Stoodfast.Fields.Optics.MultipleReflection
import Stoodfast.Fields.Optics.ParaxialImaging
import Stoodfast.Fields.Quantum.AtomsOscillator
import Stoodfast.Fields.Quantum.ClosedFormLimits
import Stoodfast.Fields.Superconductivity.CriticalState
import Stoodfast.Fields.Superconductivity.TwoFluid
import Stoodfast.Fields.Thermodynamics.EnergyBalances
import Stoodfast.Fields.Thermodynamics.GasCycles
import Stoodfast.Fields.Thermodynamics.PressureCorrections
import Stoodfast.Fields.Thermodynamics.SecondLaw
import Stoodfast.Fields.Thermodynamics.VanDerWaalsExpansion
import Stoodfast.Fields.Thermoelectrics.Devices
import Stoodfast.Fields.Transport.ClosedForms

/-!
# Stoodfast Lean

Machine-checked foundations for the formulas of science, built on Mathlib. Each formula is
proved from cited textbook definitions, with its units checked; `docs/links.json` maps each
Stoodfast formula to the theorems behind it. A guide is in `docs/index.md`.

## The layers

Each fact is proved once, in the lowest layer it belongs to, and the layers above import it.

1. **Units** (`Stoodfast.Units`): dimensions over the seven SI base quantities, quantities
   that carry their dimension, the exact SI constants, and dimensional homogeneity
   (pure-number arguments, monomials, the Buckingham π theorem).
2. **Mathematics**: Mathlib.
3. **Physics** (`Stoodfast.Physics`, the root): first-order linear differential equations
   and conservation laws (`Stoodfast.Physics.ODE`), statistical mechanics, thermodynamics,
   kinetics (mass action and reaction networks), continuum mechanics, electromagnetism,
   classical mechanics, superconductivity.
4. **Chemistry, transport and materials** (`Stoodfast.Chemistry`, `Stoodfast.Transport`,
   `Stoodfast.Materials`), built on physics.
5. **Biochemistry and medicine** (`Stoodfast.Biochemistry`, `Stoodfast.Medicine`), built on
   chemistry and kinetics; per-field formula files live in `Stoodfast.Fields`.

## Assumed models versus derived results

Modelling assumptions (mass-action kinetics, an ideal gas, a free-electron metal, a lumped
circuit, ...) are Lean definitions with their textbook source, taken as hypotheses by the
theorems that use them; they are never axioms. Every linked theorem uses only Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Each link is labelled
`derived` (follows from a lower layer), `solves-model` (the formula solves a stated model),
`identity`, `limits` (only its limiting cases are proved) or `units-only` (only dimensional
consistency is checked). Empirical laws cannot be proved true: for those Lean proves units,
consistency, limits and that the stated solution solves the stated model, and says so.
-/
