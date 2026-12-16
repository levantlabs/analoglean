import AnalogLean
import NetCheck.Dev.Bridge
import NetCheck.Dev.BridgeForced
import NetCheck.Dev.BridgeFreq
import NetCheck.Dev.BridgeFreqX
import NetCheck.Dev.Dead
import NetCheck.Dev.BridgeStates2
import NetCheck.JoinFitStab
import NetCheck.JoinFitPVT
import NetCheck.JoinX

/-!
Axiom audit. Each result below must depend only on `propext`, `Classical.choice` and
`Quot.sound`; `scripts/acceptance.sh` reads this output and fails on any other axiom.
-/

-- generated instances (reference model and second model)
#print axioms FoldedCascodeRef.spec
#print axioms FoldedCascodeRef.witness
#print axioms FoldedCascodeMobDeg.spec
#print axioms FoldedCascodeMobDeg.witness
-- envelope-level composed theorem and the reference model's envelope theorem
#print axioms FCEnv.composed
#print axioms Level1T.sat
-- legacy results (textbook formulas, single temperature)
#print axioms FC.gain_from_sizes
#print axioms FC.all_saturated
#print axioms gain_cert
#print axioms FC.gain_route2
-- netlist semantics: from LeafSem on every leaf of a cover to the final theorem
#print axioms Net.dc_solution_isolated
-- the netlist checker is sound: a passing cover check gives the final theorem
#print axioms NetSound.checkCover_sound
-- the same for a certificate given as text: parse it, then the cover check
#print axioms NetSound.checkCert_sound
-- gain semantics: from the DC and gain leaf contracts on a cover to the DC-and-gain theorem
#print axioms Net.dc_gain_of_check
-- the gain checker is sound: a passing gain cover check gives the DC-and-gain theorem
#print axioms NetSound.checkCoverGain_sound
-- the same for a gain certificate given as text (NC2)
#print axioms NetSound.checkGCert_sound
-- gain form 3 (output-forced): from the form-3 leaf contract on a cover to MeetsForced
#print axioms Net.forced_gain_of_check
-- non-vacuous restatements: a passing check also proves the ranges non-empty
#print axioms NetSound.checkCert_sound_nonvacuous
#print axioms NetSound.checkGCert_sound_nonvacuous
-- the forced checker is sound: a passing forced cover check gives MeetsForced (no other hypotheses)
#print axioms NetSound.checkCoverForced_sound
-- the same for a forced certificate given as text (NC3)
#print axioms NetSound.checkFCert_sound
-- the UGF checker is sound (stage S1, constant capacitances): a passing NC4 certificate gives,
-- besides the gain theorem, MeetsUGF (only hypothesis: the gain spec is a loop break)
#print axioms NetSound.checkUCert_sound
-- stage S2 (Meyer capacitances): the slice chain gives MeetsUGF2 over every admissible
-- capacitance matrix, and admissible matrices lie in the checker's box
#print axioms Net.meetsUGF2_of_slices
#print axioms Net.capAdm_box
-- the S2 UGF checker is sound: a passing certificate gives the gain theorem and MeetsUGF2
#print axioms NetSound.checkCoverUgf2_sound
#print axioms NetSound.checkUCert2_sound
-- all DC states (spec §14): a passing NS1 certificate gives AllStates (every DC solution
-- of the netlist in the box lies in exactly one claimed window, unique there), no other hypotheses
#print axioms NetSound.States.checkSCert_sound
#print axioms NetSound.States.checkStates_sound
-- the count: AllStates with pairwise apart windows gives exactly |W| solutions
#print axioms Net.AllStates.ncard
-- slope-matrix uniqueness (route B) with per-terminal derivative hulls: uniqueness in a tube
-- from the slope box
#print axioms Net.SlopeHull.unique_of_netlist2
-- states v2 (spec §14.14, slope existence): a passing NS2 certificate gives AllStates, no other
-- hypotheses; existence and uniqueness in each state's box from the contraction and self-map
-- bounds (Banach fixed point on the box)
#print axioms NetSound.States.checkSCert2_sound
#print axioms NetSound.States.checkStates2_sound
#print axioms Net.SlopeFix.existsUnique_of_netlist2
-- stage S3 (phase margin, spec §13.11): the ω and μ slice chains give MeetsPM2 over every
-- admissible capacitance matrix; the S3 checker is sound: a passing NC5 certificate gives the gain
-- theorem and MeetsPM2, and with f also MeetsUGF2
#print axioms Net.meetsPM2_of_slices
#print axioms NetSound.checkCoverPM2_sound
#print axioms NetSound.checkPMCert2_sound
#print axioms NetSound.checkCoverPMUgf2_sound
#print axioms NetSound.checkPMUgfCert2_sound
-- pin of the trusted loop gain: LoopGainAtC determines T, so the specs' "∃ T" is "the T"
#print axioms Net.loopGainAtC_unique
-- dead state: every element dead at v ⇒ DC solution with every MOS current exactly 0
#print axioms Net.dead_isDCSolution
-- dead-state check (spec §15): soundness and the two-solutions corollary
#print axioms NetSound.checkDead_sound
#print axioms NetSound.two_states_of
-- device-model interface: the generic DC check at the Level1T record is the original check
#print axioms NetCheck.Dev.checkCert_level1t
-- the generic gain, forced, UGF (S1, S2) and PM checks at the Level1T record are the original checks
#print axioms NetCheck.Dev.checkGCert_level1t
#print axioms NetCheck.Dev.checkFCert_level1t
#print axioms NetCheck.Dev.checkUCert_level1t
#print axioms NetCheck.Dev.checkUCert2_level1t
#print axioms NetCheck.Dev.checkPMCert2_level1t
-- device contract: the Level1T checker record is sound for the Level1T model
#print axioms NetSound.level1tContract
-- device contract (DC): the generic DC check is sound under any contract; the reference
-- statement from it
#print axioms NetSound.checkCert_soundM
#print axioms NetSound.checkCert_sound_level1tM
#print axioms NetSound.checkCert_sound_nonvacuous_level1tM
-- device contract (gain): generic gain soundness and the reference statements from it
#print axioms NetSound.checkGCert_soundM
#print axioms NetSound.checkGCert_sound_level1tM
#print axioms NetSound.checkGCert_sound_nonvacuous_level1tM
-- device contract (forced): generic forced soundness and the reference statement from it
#print axioms NetSound.checkFCert_soundM
#print axioms NetSound.checkFCert_sound_level1tM
-- device contract (UGF, stage S1): generic UGF soundness and the reference statement from it
#print axioms NetSound.checkUCert_soundM
#print axioms NetSound.checkUCert_sound_level1tM
-- second device model (Level1Lin): its contract with the checker record level1lin
#print axioms NetSound.level1linContract
-- S2 capacitances, PM and crossover over a generic device model: bridge of the generic
-- crossover check, capacitance contracts of both records, the trusted (Md, Mc) specs equal to
-- the originals at (level1tModel, level1tCap), generic S2 UGF / PM / crossover soundness
#print axioms NetCheck.Dev.checkPMXCert_level1t
#print axioms NetSound.level1tContractC
#print axioms NetSound.level1linContractC
#print axioms Net.capAdmM_level1t
#print axioms Net.meetsUGF2M_level1t
#print axioms Net.meetsPM2M_level1t
#print axioms Net.meetsXover2M_level1t
#print axioms Net.meetsPMDeg2M_level1t
#print axioms NetSound.checkUCert2_soundM
#print axioms NetSound.checkPMCert2_soundM
#print axioms NetSound.checkPMUgfCert2_soundM
#print axioms NetSound.checkPMXCert_soundM
-- third device model (Level1BD): bulk-charge vdsat = d/m and DIBL; its contract with the checker
-- record level1bd, and the law's boundary tied to vdsat
#print axioms NetSound.level1bdContract
#print axioms Net.Dev.Level1BD.id_sat
#print axioms Net.Dev.Level1BD.tri_eq_sat_at_vdsat
-- its states v2 record level1bdS meets the states contract (spec §14.14.9), and the law it rests on
#print axioms NetSound.BDStates.level1bdContractS
#print axioms Net.Dev.Level1BD.id_eq_law
-- vdsat is each model's saturation boundary: the current is the saturation law
-- wherever the overdrive is positive and vdsat ≤ vds
#print axioms Net.level1tModel_cur_sat
#print axioms Net.Dev.Level1Lin.cur_sat
#print axioms Net.Dev.Level1BD.cur_sat
-- the generic definitions equal the originals at the reference model (by rfl)
#print axioms Net.level1tModel_bind
#print axioms Net.mosDrainCurM_level1t
#print axioms Net.residualM_level1t
#print axioms Net.isDCSolutionM_level1t
#print axioms Net.meetsSpecM_level1t
#print axioms Net.transferGainM_level1t
#print axioms Net.loopGainM_level1t
#print axioms Net.meetsGainM_level1t
#print axioms Net.meetsForcedM_level1t
#print axioms Net.loopGainAtM_level1t
#print axioms Net.meetsUGFM_level1t
-- unary functions (spec §3.9): the lifts enclose the tags' meanings `UFun.eval`
#print axioms NetSound.Unary.Form.una_encl
#print axioms NetSound.Unary.QForm.una_encl
-- dead state over a device model (spec §15): bridge, contract, generic soundness, reference
-- statement re-derived, trusted OffAtM equal to OffAt at the reference model
#print axioms NetCheck.Dev.checkDead_level1tD
#print axioms NetSound.level1tContractD
#print axioms NetSound.level1linContractD
#print axioms NetSound.checkDeadD_soundM
#print axioms NetSound.two_states_ofM
#print axioms NetSound.checkDead_sound_level1tD
#print axioms Net.offAtM_level1t
-- states v2 over a device model (spec §14.14): bridge, reference contract, generic soundness,
-- trusted AllStatesM equal to AllStates at the reference model (checkSCert2_sound above is the
-- generic theorem at level1tContractS)
#print axioms NetCheck.Dev.checkSCert2_level1tS
#print axioms NetSound.States.level1tContractS
#print axioms NetSound.States.checkStates2G_soundM
#print axioms NetSound.States.checkSCert2G_soundM
#print axioms Net.allStatesM_level1t
#print axioms Net.AllStatesM.ncard
#print axioms NetSound.tube_unique_M
#print axioms NetSound.fexclOk_sound
#print axioms NetSound.fexclQOk_sound
#print axioms NetSound.unionOK_level1t
#print axioms NetSound.States.checkSCert3G_soundM
#print axioms NetSound.States.checkSCert3_level1t_sound
#print axioms NetSound.States.checkSShards3G_soundM
#print axioms NetSound.States.checkSShards3_sound
#print axioms Net.confinedM_level1t
#print axioms NetSound.States.checkCCertG_soundM
#print axioms NetSound.States.checkCCert_sound
#print axioms NetSound.States.confined_of_allStates
#print axioms Net.confinedSlicedM_level1t
#print axioms NetSound.States.confinedSliced_of
#print axioms NetSound.States.confinedSlicedM_of
#print axioms NetSound.States.confined_of_confinedSliced
-- spec §16: the semantics with vt0 offsets and ranged resistors equals the generic one on a
-- plain netlist
#print axioms Net.isDCSolutionX_iff_plain
#print axioms Net.meetsSpecX_iff_plain
#print axioms Net.exists_crossover
#print axioms NetSound.Degrees.degOk_sound
#print axioms NetSound.checkPMXCert_sound
-- spec §17: the Shockley diode law carries no current at equal end voltages
#print axioms Net.Dev.Shockley.cur_zero
-- dead state with extra branches (spec §15 over §16/§17): a passing checkDeadX gives
-- IsDCSolutionX and OffAtM 0 for any MOS model with ContractD and any diode model with
-- ContractDioD (zero current at zero voltage); the Shockley law meets ContractDioD
#print axioms NetSound.checkDeadX_soundM
#print axioms NetSound.shockleyContractDioD
-- the DC check with extra branches (spec §16.4, §17.3-§17.5): a passing checkCertX with the
-- Shockley shape check on a netlist without vt0 offsets gives the isolated DC solution of
-- IsDCSolutionX (ranged resistors and Shockley diodes as branches) for any MOS model with a
-- contract
#print axioms NetSound.checkCertX_soundM
#print axioms NetSound.checkCertX_soundM_nonvacuous
-- two DC states with extra branches: a passing checkCertX and a passing checkDeadX apart from
-- the spec's windows give two different IsDCSolutionX solutions (generic in the MOS model)
#print axioms NetSound.two_states_ofX
#print axioms NetSound.two_states_ofX_shockley
-- states v2 over the second device model (spec §14.14.10): the generic per-terminal slope schema
-- (two-piece oriented law, hull slopes from the partials' ranges) and Level1Lin's states contract
-- with the record level1linS
#print axioms Net.SlopeSchema.termSlope2_schema
#print axioms NetSound.States.level1linContractS
-- fitted device family (spec §18): a passing fitted DC / gain check implies the statement over
-- every device family meeting the fit table's bands (`Net.LocalFit`, trusted definition)
#print axioms NetSound.Fit.checkCertF_sound
#print axioms NetSound.Fit.checkGCertF_sound
-- fitted device family: a fit table whose windows pass `fitsOk` is met by its own polynomials
-- (non-vacuity), and the fitted DC semantics agrees with the generic one for a model whose
-- current depends only on terminal differences (level1t is one)
#print axioms NetSound.Fit.fitsAllF_of_fitsOk
#print axioms Net.fitsAllF_poly
#print axioms Net.isDCSolutionF_iff_M
#print axioms Net.diffOnly_level1t
-- PVT box (spec §18.8): a passing coordinate-fit DC / gain check implies the
-- statement over every process-indexed family meeting the coordinate fit table's bands
-- (`Net.FitsAllFP`); non-vacuity from the table check; the fitted gain statement implies
-- the PVT one for a netlist without model lists (`Ota5UnityFitGainTt27` is an instance); the
-- loop break keeps the process values; at a point the PVT gain is the fitted kind's
#print axioms NetSound.FitPVT.checkCertC_sound
#print axioms NetSound.FitPVT.checkGCertC_sound
#print axioms NetSound.FitPVT.fitsAllFP_of_ok
#print axioms Net.fitsAllFP_poly
#print axioms Net.gain_embed
#print axioms Net.procVals_breakAt
#print axioms Net.meetsGainFP_iff_Dp
-- the checker's shared evaluation computes the same forms; the sign-off lemmas of sharded
-- coordinate-fit modules
#print axioms NetSound.FitPVT.monoV_tab
#print axioms NetSound.FitPVT.monoCT_eq
#print axioms NetSound.FitPVT.cpolyT_eq
#print axioms NetSound.FitPVT.termCs_eq
#print axioms NetSound.FitPVT.curCT_eq
#print axioms NetSound.FitPVT.derCT_eq
#print axioms NetCheck.JoinFitPVT.tree_split
#print axioms NetCheck.JoinFitPVT.gtree_split
#print axioms NetCheck.JoinFitPVT.cover
#print axioms NetCheck.JoinFitPVT.coverGain
-- closed-loop stability (spec §19): the trusted statement's pins
-- (AnalogLean/Net/Dev/StabSem.lean),
-- the matrix lemmas and the soundness of the checker NetCheck.Dev.checkStabCert
#print axioms Net.pencilStable_iff_spectrum
#print axioms Net.not_pencilStable_of_common_kernel
#print axioms Net.not_pencilStable_of_zero_row
#print axioms Net.not_stableAt2_of_det_eq_zero
#print axioms Net.not_pencilStable_negG
#print axioms Net.not_pencilStable_osc
#print axioms Net.stableAt2M_level1t
#print axioms Net.capAdmU_fst
#print axioms Net.capAdmU_cox_zero
-- bandwidth under a device model: the bridge to the reference model (AnalogLean/Net/Dev/BWBridge.lean)
#print axioms Net.termStampU_meyerTerm
#print axioms Net.forall₂_transfer2
#print axioms Net.capAdmUM_level1t
#print axioms Net.meetsBW2M_level1t
#print axioms NetSound.Stab.pencilStable_of_lyap
#print axioms NetSound.Stab.yOk_sound
#print axioms NetSound.checkStabCert_soundM
#print axioms NetSound.checkStabCert_sound
-- difference windows and gain-factor offsets (spec §16.3, §16.8): a passing checkCertXW gives
-- the DC theorem over IsDCSolutionX with MeetsDiff; the slot-0 gain scaling of the three
-- models, the device current under Params.muScale, and the checker's |beta| <= 1/2 bound
#print axioms NetSound.checkCertXW_soundM
#print axioms NetSound.checkCertXW_soundM_nonvacuous
#print axioms Net.level1tModel_slot0Gain
#print axioms Net.level1lin_slot0Gain
#print axioms Net.level1bd_slot0Gain
#print axioms Net.cur_muScale
#print axioms Net.betaOffVal_bound
-- closed-loop bandwidth and peaking check (AnalogLean/Net/Dev/BWBox.lean, BWSlice.lean, BWSound.lean)
#print axioms NetSound.capAdmUM_cuBoxM
#print axioms NetSound.cuCR_okM
#print axioms NetSound.acM_of_bw_slice
#print axioms NetSound.transferAtCM_of_slice
#print axioms NetSound.magLH_sound
#print axioms NetSound.meetsBW2M_of_leaf
#print axioms NetSound.checkBWCert_soundM
#print axioms NetSound.checkBWCert_sound
-- the loop break under the semantics with offsets, ranged resistors and diodes: each element of
-- the broken netlist is evaluated at its own point of N extended by the test voltage, and at
-- vt = v g the broken residual is the residual of N
#print axioms NetSound.pAt_breakAt
#print axioms NetSound.residualX_breakAt
-- gain semantics with offsets (GainSemX): the loop gain as a transfer gain from the test voltage,
-- uniqueness, the reduction to MeetsGainM on a plain netlist, independence of the diode model
-- without diodes, the unchanged operating point, and the frozen-offset reading of a transfer
-- gain from a parameter no offset expression reads
#print axioms NetSound.loopGainX_iff
#print axioms NetSound.TransferGainX.unique
#print axioms NetSound.LoopGainX.unique
#print axioms NetSound.meetsGainX_iff_plain
#print axioms NetSound.meetsGainX_diodes_nil
#print axioms NetSound.isDCSolutionX_iff_residualBrkX
#print axioms NetSound.transferGainX_iff_frozen
-- the gain check with offsets (spec §16.9): a passing checkGCertX gives the isolated DC
-- solution of IsDCSolutionX with MeetsSpecX and MeetsGainX, for any MOS model with a contract
#print axioms NetSound.checkGCertX_soundM
#print axioms NetSound.checkGCertX_soundM_nonvacuous
-- kernel sign-off of fitted gain and stability modules (gen.net.signoff kinds gain_fit,
-- stab2): the join lemmas that assemble the per-leaf decide +kernel facts into the cover check
#print axioms NetCheck.JoinFitStab.fgtree_leaf
#print axioms NetCheck.JoinFitStab.fgtree_split
#print axioms NetCheck.JoinFitStab.fgleaf_of_parts
#print axioms NetCheck.JoinFitStab.coverFitGain
#print axioms NetCheck.JoinFitStab.ytree_leaf
#print axioms NetCheck.JoinFitStab.ytree_split
#print axioms NetCheck.JoinFitStab.stabLeaf_of_parts
#print axioms NetCheck.JoinFitStab.coverStab
#print axioms NetCheck.JoinX.xtree_leaf
#print axioms NetCheck.JoinX.xtree_split
#print axioms NetCheck.JoinX.coverX
#print axioms NetCheck.JoinX.xwtree_leaf
#print axioms NetCheck.JoinX.xwtree_split
#print axioms NetCheck.JoinX.xwleaf_of_parts
#print axioms NetCheck.JoinX.coverXW
#print axioms NetCheck.JoinX.gxtree_leaf
#print axioms NetCheck.JoinX.gxtree_split
#print axioms NetCheck.JoinX.gxleaf_of_parts
#print axioms NetCheck.JoinX.coverGainX
