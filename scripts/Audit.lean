/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

import NanofluidFormal
import Upstream
import Solution

/-! Axiom audit: every headline theorem must depend only on `propext`, `Classical.choice`,
`Quot.sound`. Run with `lake env lean scripts/Audit.lean`. -/
open Nanofluid
-- Section 4
#print axioms Closures.printed_closure_limit
#print axioms Closures.corrected_closure_limit
#print axioms Closures.printed_over_corrected_hasDerivAt
#print axioms Closures.murshedSphere_homogeneous
#print axioms Closures.murshedSphere_dilute
#print axioms Closures.murshedSphere_dilute_h0
#print axioms Closures.dilute_h0_eq_maxwell_iff
#print axioms Closures.dilute_ratio_value
#print axioms Closures.murshedCylinder_h0_g1
#print axioms Closures.murshedCylinder_dilute_h0
#print axioms Closures.cylCoeff_lt_sphCoeff_iff
#print axioms Closures.cylCoeff_eq_sphCoeff_iff
#print axioms Closures.aligned_below_sphere
#print axioms Closures.isotropic_above_sphere
#print axioms Closures.threshold_value
#print axioms Closures.maxwellCoatedSphere_g1
#print axioms Closures.coatedSphereEquiv_h0
#print axioms Closures.coated_counterexample
-- Proposition 1 and Corollary 1
#print axioms Sensitivity.Drift.meanU_pos
#print axioms Sensitivity.Drift.meanU_lt_one
#print axioms Sensitivity.Drift.hasDerivAt_I
#print axioms Sensitivity.prop1_flat_nusselt
#print axioms Sensitivity.prop1_flat
#print axioms Sensitivity.cor1_flat
#print axioms Sensitivity.prop1_curved_nusselt
#print axioms Sensitivity.prop1_curved
#print axioms Sensitivity.cor1_curved
-- Lemma 1, Propositions 6 and 7
#print axioms Asymptotic.asym_comparison
#print axioms FarField.prop6a
#print axioms FarField.prop6b
#print axioms FarField.prop7_flat
#print axioms FarField.prop7_curved
-- Proposition 5(2) and Corollary 2 at S = 0 (consequences of the closed form)
#print axioms Exact.NuStar_pos
#print axioms Exact.NuStar_neg
#print axioms Exact.NuStar_tendsto_one
#print axioms Exact.NuStar_hasDerivAt_fixedC
#print axioms Exact.fixedC_sign
#print axioms Exact.fixedC_elasticity
#print axioms Exact.Q_zero_pos
-- Lemma 2 and Proposition 2(c)
#print axioms Modes.growth_bound
#print axioms Modes.prop2c
-- Proposition 2(b)
#print axioms Modes.prop2b_envelope
#print axioms Modes.prop2b_psi_bound
#print axioms Modes.prop2b_algebraic
#print axioms Modes.prop2b_tendsto
-- Observation 4 (pressure elimination)
#print axioms Elimination.pressure_elimination
#print axioms Elimination.printed_inconsistent
-- Global existence for ODEs (reusable)
#print axioms GlobalODE.exists_hasDerivWithinAt_Icc
#print axioms GlobalODE.exists_hasDerivWithinAt_Ici
#print axioms GlobalODE.exists_linear_second_order
-- Proposition 2: non-uniqueness and decay, cases (b), (c)
#print axioms Modes.prop2b_family
#print axioms Modes.prop2c_tendsto
#print axioms Modes.prop2c_family
-- Real digamma function (reusable)
#print axioms Digamma.psi_add_one
#print axioms Digamma.psi_monotoneOn
#print axioms Digamma.psi_continuousOn
#print axioms Digamma.tendsto_halfShift_sum
#print axioms Digamma.halfShift_strictAntiOn
#print axioms Digamma.halfShift_tendsto_zero
-- Proposition 5(3)
#print axioms Exact.gfun_strictMonoOn
#print axioms Exact.gfun_tendsto_one
#print axioms Exact.exists_unique_threshold
#print axioms Exact.elasticity_fixedB
#print axioms Exact.reversal_threshold
-- Proposition 2(a): decay and non-uniqueness (flat)
#print axioms Modes.decay_forced
#print axioms Modes.tendsto_zero_of_diff_ineq
#print axioms Modes.prop2a_tendsto
#print axioms Modes.prop2a_family
-- Hermite integral and the selected solution (Prop. 5(1), S = 0)
#print axioms Exact.hasDerivAt_M
#print axioms Exact.M_ibp
#print axioms Exact.hermite_ode
#print axioms Exact.M_zero
#print axioms Exact.selected_solution
-- Proposition 3(1) / 5(1), F = xi, S = 0: uniqueness of the selected solution
#print axioms Exact.M_le_upper
#print axioms Exact.M_ge_lower
#print axioms Exact.selected_unique_abstract
#print axioms Exact.selected_problem
-- Proposition 3(2), F = xi, S = 0: truncations converge
#print axioms Exact.growth_of_pos
#print axioms Exact.truncSol_spec
#print axioms Exact.truncation_converges
-- Upstream candidate (Mathlib style): global existence for time-dependent Lipschitz ODEs
#print axioms ODE.exists_isIntegralCurveOn_Icc_of_lipschitzWith
#print axioms ODE.exists_isIntegralCurveOn_Ici_of_lipschitzWith
#print axioms ODE.exists_isIntegralCurveOn_Ici_linear
-- Slow and fast modes, Prop. 3 for a general drift F = xi + delta + r
#print axioms Nanofluid.SlowMode.slow_limit
#print axioms Nanofluid.SlowMode.slow_limit_ne_zero
#print axioms Nanofluid.SlowMode.Drift.of_exp
#print axioms Nanofluid.GlobalODE.linear_second_order_unique
#print axioms Nanofluid.SelectedGeneral.wronskian_ne_zero
#print axioms Nanofluid.SelectedGeneral.exists_slow_mode
#print axioms Nanofluid.SelectedGeneral.fast_mode
#print axioms Nanofluid.SelectedGeneral.prop3_selected
#print axioms Nanofluid.SelectedGeneral.prop3_truncation
#print axioms Nanofluid.SelectedGeneral.prop3_nusselt
#print axioms Nanofluid.SelectedGeneral.prop3_resonance
-- Prop. 5(1) for every S, 0 <= mu < 2 (Hermite functions of order nu < 1)
#print axioms Nanofluid.Shifted.hermiteH_of_neg
#print axioms Nanofluid.Shifted.prop5_selected
#print axioms Nanofluid.Shifted.prop5_selected_ge_one
#print axioms Nanofluid.Shifted.prop5_S0_ge_one
-- Prop. 5(2): positivity and first resonance; fast-mode asymptotics (general drift)
#print axioms Nanofluid.Critical.prop5_positive
#print axioms Nanofluid.Critical.prop5_resonance_two
#print axioms Nanofluid.FastMode.laplace_tail
#print axioms Nanofluid.FastMode.fast_model
#print axioms Nanofluid.FastMode.fast_asymptotics
#print axioms Nanofluid.FastMode.fast_asymptotics_gauss
#print axioms Nanofluid.FastMode.integrableOn_rem_of_exp
-- Hermite functions of every order, Prop. 5 for every mu (HermiteAll)
#print axioms HermiteAll.hermiteH_rec
#print axioms HermiteAll.hasDerivAt_hermiteH
#print axioms HermiteAll.hermiteH_zero
#print axioms HermiteAll.hasDerivAt_hseq
#print axioms HermiteAll.hermite_eq_hseq
#print axioms HermiteAll.hermite_zero
#print axioms HermiteAll.isSol_E
#print axioms HermiteAll.fast_E
#print axioms HermiteAll.prop5_selected_nat
#print axioms HermiteAll.prop5_selected_all
#print axioms HermiteAll.prop5_S0_all
-- Prop. 4, stationary part (StartupSpectral)
#print axioms Spectral.Phi_lower
#print axioms Spectral.decay
#print axioms Spectral.fast_mem
#print axioms Spectral.slow_not_mem
#print axioms Spectral.prop4_eigen
#print axioms Spectral.pos_of_lt
#print axioms Spectral.neg_of_gt
#print axioms Spectral.inner_eq
#print axioms Spectral.prop4_ground
#print axioms Spectral.prop4_S0
-- Kummer basis (KummerBasis)
#print axioms Kummer.hasDerivAt_psum
#print axioms Kummer.kc_entire
#print axioms Kummer.kummer_ode
#print axioms Kummer.isSol_kE
#print axioms Kummer.isSol_kO
#print axioms Kummer.kummer_basis
#print axioms Kummer.kummer_slow
-- Palomar challenge statements (Solution.lean)
#print axioms NanofluidChallenge.fast_mode
#print axioms NanofluidChallenge.selected_problem
#print axioms NanofluidChallenge.eigenvalue_iff
#print axioms NanofluidChallenge.ground_state_comparison
#print axioms NanofluidChallenge.spectrum
#print axioms NanofluidChallenge.exact_selected
#print axioms NanofluidChallenge.eigenvalues_linear
-- Upstream: Sturm comparison/separation, Kneser
#print axioms ODE.IsSturmSolOn.eq_zero_of_eq_zero
#print axioms ODE.exists_next_zero
#print axioms ODE.sturm_comparison
#print axioms ODE.sturm_separation
#print axioms ODE.exists_zero_of_le_Q
#print axioms ODE.le_sub_of_Q_le
#print axioms ODE.subsingleton_zeros_of_Q_nonpos
#print axioms ODE.kneser_nonoscillation
#print axioms ODE.kneser_oscillation
#print axioms ODE.kneser_oscillation_unbounded
#print axioms ODE.tendsto_div_of_hasDerivWithinAt
#print axioms ODE.hasDerivAt_picone
#print axioms ODE.sturm_picone
#print axioms ODE.lyapunov_inequality
#print axioms ODE.lyapunov_disconjugate
-- Prop. 4, time-dependent part (StartupEvolution)
#print axioms ODE.integral_quadratic_nonneg
#print axioms Evolution.spectral_gap
#print axioms Evolution.continuousOn_energy
#print axioms Evolution.hasDerivAt_energy
#print axioms Evolution.energy_deriv_eq
#print axioms Evolution.energy_decay
#print axioms Evolution.prop4_startup
#print axioms Evolution.prop5_startup_S0
#print axioms Evolution.continuousOn_param_integral
#print axioms Evolution.tendsto_pairing_zero
#print axioms Evolution.tendsto_energy_sub
#print axioms Evolution.isHeatSolOn_sub
-- Ground-state existence, Prop. 4 for a general drift (GroundStateExistence)
#print axioms GroundStateExistence.two_scale_tail
#print axioms GroundStateExistence.pos_of_tail
#print axioms GroundStateExistence.sol_close
#print axioms GroundStateExistence.dsol_close
#print axioms GroundStateExistence.exists_zero_of_large
#print axioms GroundStateExistence.no_zero_of_nonpos
#print axioms GroundStateExistence.exists_groundState
#print axioms GroundStateExistence.prop4_general
-- Prop. 4(3), growth on truncated domains (StartupGrowth)
#print axioms Growth.pos_near
#print axioms Growth.exists_zero_of_lt
#print axioms Growth.truncGround
#print axioms Growth.groundState_le_muL
#print axioms Growth.tendsto_muL
#print axioms Growth.pairing_deriv_eq
#print axioms Growth.pairing_evolution
#print axioms Evolution.pairing_sq_le
#print axioms Growth.prop4_growth
#print axioms GroundStateExistence.groundState_sInf
-- Heat kernel and the Dirichlet problem on the half-line (HeatKernel)
#print axioms Heat.hasDerivAt_K_comp
#print axioms Heat.kernel_bound
#print axioms Heat.hasDerivAt_integral_Ioi
#print axioms Heat.D_nonneg
#print axioms Heat.D_le
#print axioms Heat.abs_heatDir_le
#print axioms Heat.abs_heatDir_le_sup
#print axioms Heat.integral_K_mul
#print axioms Heat.tendsto_heatDir_trace
#print axioms Heat.tendsto_heatDir_asymp
-- Explicit cold start-up for F = xi on the half-line (StartupExplicit)
#print axioms Explicit.hasDerivAt_U_x
#print axioms Explicit.hasDerivAt_U_xx
#print axioms Explicit.hasDerivAt_U_t
#print axioms Explicit.moment_gsel
#print axioms Explicit.startup_exists
#print axioms Explicit.startup_rate
#print axioms Explicit.startup_asymp
#print axioms Explicit.prop4_halfline_S0
#print axioms Heat.abs_Dx_le
#print axioms Heat.abs_integral_Dx_le
#print axioms Heat.gauss_combine
#print axioms Heat.abs_heatDir_le_gauss
#print axioms Explicit.startup_rate_deriv
#print axioms Explicit.gsel_gauss
#print axioms Explicit.startup_gauss
#print axioms Explicit.startup_L2
#print axioms Explicit.startup_L2_lower
#print axioms Heat.hasDerivAt_heatDir_x
#print axioms Heat.hasDerivAt_heatDir_xx
#print axioms Heat.hasDerivAt_heatDir_t
-- Remark 2, constant drift (StartupConstant)
#print axioms ConstantDrift.constant_exists
#print axioms ConstantDrift.constant_rate
-- Uniqueness and well-posedness of the start-up problem (Uniqueness)
#print axioms Uniqueness.hasDerivAt_cutE
#print axioms Uniqueness.cutE_deriv_le
#print axioms Uniqueness.halfline_unique
#print axioms Uniqueness.abs_heatDir_le_unif
#print axioms Uniqueness.Hst_isHalfSol
#print axioms Uniqueness.Hst_bdd
#print axioms Uniqueness.startup_class_unique
#print axioms Uniqueness.Hst_mem
#print axioms Uniqueness.prop4_S0_wellposed
-- Prop. 5 numerical values (NuNumeric, MuStarNumeric)
#print axioms NuNumeric.Gamma_quarter_bounds
#print axioms NuNumeric.NuStar_five_halves_eq
#print axioms NuNumeric.NuStar_five_halves
#print axioms NuNumeric.prop5_example
#print axioms MuStar.halfShift_bounds
#print axioms MuStar.gfun_bounds
#print axioms MuStar.prop5_3_values
-- Prop. 4, discreteness of the spectrum for a general drift (Spectrum)
#print axioms Spectrum.zeros_tail_subsingleton
#print axioms Spectrum.zeros_spacing
#print axioms Spectrum.zero_count_bound
#print axioms Spectrum.tail_zero
#print axioms Spectrum.zeros_card_lt
#print axioms Spectrum.eigen_finite_below
#print axioms Spectrum.prop4_discrete
#print axioms Spectrum.Zc_mono
#print axioms Spectrum.exists_Zc_ge
#print axioms Spectrum.tail_near
#print axioms Spectrum.Zc_locally_const
#print axioms Spectrum.muK_eigen
#print axioms Spectrum.muK_unbounded
#print axioms Spectrum.eigen_infinite
#print axioms Spectrum.prop4_spectrum
-- Lemmas extracted when splitting long proofs (2026-11-28)
#print axioms Modes.energy_two_sided
#print axioms FarField.tendsto_atTop_of_ratio_log
