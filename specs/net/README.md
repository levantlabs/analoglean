# Netlists and ranges files

SPICE netlists with ranges files, the inputs of the netlist checker. This page gives the format
and indexes every netlist in this directory. The two sections after the format, `fc_unity` and
`ota5_unity`, are detailed write-ups of the two netlists that are frozen. Every theorem file's
header names the netlist and ranges file it was generated from.

| Netlist | Circuit | MOS devices | Unknown nodes | Theorem files generated from it |
|---|---|---|---|---|
| `beta_mult.sp` | Beta-multiplier (constant-gm) current reference, no start-up circuit | 4 | 3 | 4: `BetaMult`, `BetaMultDead`, `BetaMultLin`, … |
| `beta_mult_startup.sp` | Beta multiplier with a start-up circuit | 6 | 4 | 2: `BetaMultStartupCold`, `BetaMultStartupNom` |
| `beta_mult_startup_pd.sp` | Beta multiplier with a one-sided start-up that pulls node P down | 6 | 4 | 5: `BetaMultStartupPd`, `BetaMultStartupPdConfine`, `BetaMultStartupPdConfineT8`, … |
| `cmos_latch.sp` | Two cross-coupled CMOS inverters | 4 | 2 | 4: `CmosLatchStates`, `CmosLatchStatesBD`, `CmosLatchStatesLam`, … |
| `fc_open.sp` | Folded cascode, open loop (gain probe) | 19 | 12 | 1: `FcOpen` |
| `fc_unity.sp` | Folded-cascode OTA in unity-gain feedback, with its bias network (write-up below) | 19 | 12 | 3: `FcUnity`, `FcUnityGain`, `FcUnityLam` |
| `latch.sp` | Two cross-coupled resistor-loaded NMOS inverters | 2 | 2 | 1: `LatchStates` |
| `miller2_unity.sp` | Two-stage Miller-compensated op-amp in unity-gain feedback | 8 | 5 | 9: `Miller2Unity`, `Miller2UnityGain`, `Miller2UnityPmCox`, … |
| `ota5_open.sp` | Five-transistor OTA, open loop (gain probe) | 6 | 4 | 3: `Ota5Open`, `Ota5OpenLam`, `Ota5OpenLin` |
| `ota5_unity.sp` | Five-transistor OTA in unity-gain feedback (write-up below) | 6 | 4 | 11: `Ota5Unity`, `Ota5UnityBD`, `Ota5UnityFitGainTt27`, … |
| `ota5_unity_cl.sp` | `ota5_unity.sp` with a 1 pF load capacitor | 6 | 4 | 6: `Ota5UnityBw25Cox`, `Ota5UnityStabCox`, `Ota5UnityUgf`, … |
| `ota5_unity_w7x.sp` | `ota5_unity.sp` on the Sky130 Monte Carlo model's geometry (W = 7 µm, L = 1 µm) | 10 | 4 | 2: `Ota5UnityW7Pvt`, `Ota5UnityW7PvtGain` |
| `ptat_diode.sp` | Self-biased PTAT current cell with diodes and a VBE + I·R2 output | 5 | 7 | 2: `PtatDiode`, `PtatDiodeDead` |

A netlist can have several ranges files (`<name>*.toml` here). The last
column counts the theorem files in `AnalogLeanCerts/` whose header names the netlist and gives
up to three of them; [docs/theorems.md](../../docs/theorems.md) lists them all with what each
proves.

## Format

- Cards: `M` (drain gate source bulk, model, `W=`, `L=`, optional `m=`), `R`, `V`, `I`.
  Ground is `0`. Models `nfet_01v8` (NMOS) and `pfet_01v8` (PMOS); the `[models]` table of
  the ranges file gives their polarity. Only connectivity, W, L and m are taken from a card;
  all process values come from the ranges file.
- W and L are in micrometres without a unit suffix (sky130 convention); `W/L = W·m/L`
  exactly. NMOS bulk is at 0, PMOS bulk at `vdd`.
- Source values in the netlist are SPICE units (V, A) and are the nominal values. A source
  named under `[sources.<name>]` in the ranges file takes that range instead (units V for
  voltage sources, µA for current sources). `iref vdd VBN 20u` drives 20 µA from `vdd`
  through the source into node `VBN`.
- Ranges file units: µA, V, µS; temperatures in °C (+273.15 gives K).

## fc_unity

Circuit A of an early DC study (not published; its `circuit_A()` with the default
arguments), written as SPICE: device names, sizes and node names kept (the study's `gnd` is
`0`). Main amplifier M1–M11 at the original folded-cascode sizes, unity gain (M2's gate is `OUT`), bias
network MB1–MB7b from one reference current (MB7a/MB7b form the self-cascode that makes
VB3; MB7a is in triode by design). Ranges: process and temperature as
`specs/folded_cascode.toml`, `vdd` 1.75–1.85 V, `vcm` 0.90–1.00 V, `iref` 19–21 µA,
`margin` = `d_min` = 0.02 V.

## ota5_unity (generality test)

**This netlist and its ranges file are the generality test of the method. They were
written and frozen at the commit `specs: freeze fc_unity and ota5_unity netlists and
ranges`, before any method code existed, sized by the hand calculation below only (no
solver, no sampling). Any later change to `ota5_unity.sp` or `ota5_unity.toml` must be
recorded in this file, under "Changes after freezing", with its reason.**

Topology: NMOS input pair M1 (gate `vcm`, non-inverting) and M2 (gate `OUT`, inverting:
unity-gain feedback), PMOS mirror load M3 (diode, node `A`) and M4 (output), NMOS tail M5
mirrored 1:1 from the NMOS diode MB1, which is fed by the ideal reference `iref`. All
L = 1 µm (λ = 0.08 V⁻¹ NMOS, 0.10 V⁻¹ PMOS). Unknown nodes: `A`, `OUT`, `P`, `VBN`.

### Hand calculation (square law, λ neglected unless stated)

Nominal: µCox,n = 300, µCox,p = 70 µA/V², Vt0n = 0.425, |Vt0p| = 0.525 V, η = 0.2,
T = 27 °C, VDD = 1.8 V, vcm = 0.9 V, iref = 20 µA. Square law `I = k/2·d²`, `k = µCox·W/L·θ`,
`θ = (T/T0)^−1.5`; `vt = vt0 − 0.001·(T − T0) + η·vsb`.

Sizing for a 20 µA tail (10 µA per side), overdrive about 0.1 V (NMOS) and 0.15 V (PMOS):

- M1, M2: `k = 2I/d² = 20/0.01 = 2000` → W/L = 6.7, chosen **8** (k = 2400, d = 0.091 V).
- M5: `k = 40/0.01 = 4000` → W/L = 13.3, chosen **16** (k = 4800, d = 0.091 V).
  MB1 = M5 (**16**) for a 1:1 mirror.
- M3, M4: `k = 20/0.0225 = 889` → W/L = 12.7, chosen **12** (k = 840, d = 0.154 V).

Nominal operating point: `P = (vcm − Vt0n − d1)/(1 + η) = (0.9 − 0.425 − 0.091)/1.2 = 0.320 V`;
`A = VDD − |Vt0p| − dp = 1.8 − 0.525 − 0.154 = 1.121 V`; `OUT ≈ vcm = 0.9 V`;
`VBN = 0.425 + 0.091 = 0.516 V`. Headroom (vds − d): M5 0.320 − 0.091 = 0.229 V;
M1 1.121 − 0.320 − 0.091 = 0.71 V; M4 1.8 − 0.9 − 0.154 = 0.75 V.

Temperature factors: θ(−40 °C) = (233.15/300.15)^−1.5 = 1.461, θ(125 °C) = 0.6545;
threshold shift +0.067 V at −40 °C, −0.098 V at 125 °C.

Worst-case corners (each formula is exact square law; numbers rounded):

- **M5 (tail) headroom = P − d5**, smallest at vcm = 0.8 V, Vt0n = 0.45, η = 0.25,
  µCox,n = 270, iref = 21 µA.
  - −40 °C: k1 = 270·8·1.461 = 3156, d1 = √(21/3156) = 0.082; vt1 = 0.517 + 0.25·P;
    P = (0.8 − 0.517 − 0.082)/1.25 = 0.161; k5 = 6312, d5 = √(42/6312) = 0.082;
    **headroom 0.080 V**.
  - 125 °C: k1 = 1414, d1 = 0.122; vt1 = 0.352 + 0.25·P; P = (0.8 − 0.352 − 0.122)/1.25 =
    0.261; d5 = 0.122; headroom 0.139 V.
- **M1 headroom = vds1 − d1 = VDD − |vtp| − dp − vcm + vtn(P)** (from `A = VDD − vsg3`,
  `P = vcm − vtn − d1`), smallest at VDD = 1.75, vcm = 1.0, |Vt0p| = 0.55, µCox,p = 63,
  Vt0n = 0.40, η = 0.15, µCox,n = 330, iref = 21 µA (dp) / 19 µA (d1).
  - −40 °C: |vtp| = 0.617, k3 = 63·12·1.461 = 1105, dp = √(21/1105) = 0.138;
    d1 = √(19/3857) = 0.070, P = (1.0 − 0.467 − 0.070)/1.15 = 0.402, vtn = 0.527;
    headroom = 1.75 − 0.617 − 0.138 − 1.0 + 0.527 = **0.522 V**.
  - 125 °C: |vtp| = 0.452, k3 = 495, dp = 0.206; d1 = √(19/1728) = 0.105,
    P = 0.516, vtn = 0.379; headroom = 1.75 − 0.452 − 0.206 − 1.0 + 0.379 = 0.471 V.
- **M4**: vds − d = VDD − OUT − dp ≥ 1.75 − 1.0 − 0.206 = 0.544 V.
- **M2, M3, MB1** are diode-connected (M2's gate and drain are both `OUT`): headroom = vt
  ≥ 0.30 V (NMOS at 125 °C), ≥ 0.45 V (PMOS).
- **Overdrive ≥ d_min = 0.02 V**: smallest at −40 °C with the largest µCox and the smallest
  current: M1 √(19/3857) = 0.070 V, M5 √(38/7714) = 0.070 V, M3/M4
  √(19/(77·12·1.461)) = 0.119 V.
- λ: the factor 1 + λ·vds ≤ 1.12 lowers each overdrive by at most 6 %; the tail mirror
  error from vds5 (0.16–0.6 V) against vds(MB1) (0.4–0.65 V) is within about ±4 %. Neither
  changes the conclusions above. Systematic offset from vds3 ≠ vds4 is a few mV.

Expected tightest device: M5 at −40 °C, vcm = 0.8 V (about 80 mV against the 20 mV
margin). Expected not tight: everything else (≥ 0.3 V).

### Changes after freezing

None.
