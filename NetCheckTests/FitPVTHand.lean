import NetCheck.Dev.FitPVTGain

/-!
# Hand tests of the coordinate-fit check (spec §18.8)

`NetCheck.Dev.FitPVT.checkGCertC` on `Ota5UnityFitGainTt27`'s inputs with its fit table written
as coordinate fits with no coordinates (`FitData.toC`: constant centres, the ten monomials with
constant coefficients) and the cards tagged `fitpvt`: that module's certificate `gcert` is
accepted, a tampered centre (100 mV) is rejected; the §18.8 item 1 and cover preconditions refuse
a non-positive coordinate half-width, a centre of degree 2, a coordinate external that no model
list holds (`ownOk`), an exponent list of the wrong length, the old `fit` tag, a transfer source
in a model list, and a duplicate card name. Hand-written in Lean (no Python reference). A table
with coordinates is tested by the generated PVT module.
-/

namespace FitPVTHand

def netlist : NetCheck.Netlist 4 2 3 where
  nodeNames := ["A", "P", "OUT", "VBN"]
  rails := [⟨"vdd", "vdd", (.ext 0)⟩, ⟨"vcm", "vcm", (.ext 1)⟩]
  techN := ⟨(.const (2 / 25 : Rat)), (1 / 1000 : Rat)⟩
  techP := ⟨(.const (1 / 10 : Rat)), (1 / 1000 : Rat)⟩
  T0 := (6003 / 20 : Rat)
  elems := [
    .mos "M1" (.named "fitpvt") .n (.free 0) (.rail 1) (.free 1) .gnd (8 / 1 : Rat) (1 / 1 : Rat),
    .mos "M2" (.named "fitpvt") .n (.free 2) (.free 2) (.free 1) .gnd (8 / 1 : Rat) (1 / 1 : Rat),
    .mos "M3" (.named "fitpvt") .p (.free 0) (.free 0) (.rail 0) (.rail 0) (12 / 1 : Rat) (1 / 1 : Rat),
    .mos "M4" (.named "fitpvt") .p (.free 2) (.free 0) (.rail 0) (.rail 0) (12 / 1 : Rat) (1 / 1 : Rat),
    .mos "M5" (.named "fitpvt") .n (.free 1) (.free 3) .gnd .gnd (16 / 1 : Rat) (1 / 1 : Rat),
    .mos "MB1" (.named "fitpvt") .n (.free 3) (.free 3) .gnd .gnd (16 / 1 : Rat) (1 / 1 : Rat),
    .isrc "iref" (.rail 0) (.free 3) (.ext 2)]

def ranges : NetCheck.Ranges 3 where
  nmos := ⟨⟨(300 / 1 : Rat), (300 / 1 : Rat)⟩, ⟨(17 / 40 : Rat), (17 / 40 : Rat)⟩, ⟨(1 / 5 : Rat), (1 / 5 : Rat)⟩⟩
  pmos := ⟨⟨(70 / 1 : Rat), (70 / 1 : Rat)⟩, ⟨(21 / 40 : Rat), (21 / 40 : Rat)⟩, ⟨(1 / 5 : Rat), (1 / 5 : Rat)⟩⟩
  T := ⟨(6003 / 20 : Rat), (6003 / 20 : Rat)⟩
  ext := [⟨(179 / 100 : Rat), (181 / 100 : Rat)⟩, ⟨(89 / 100 : Rat), (91 / 100 : Rat)⟩, ⟨(98 / 5 : Rat), (102 / 5 : Rat)⟩]

def spec : NetCheck.Spec 4 where
  margin := (1 / 50 : Rat)
  dMin := (1 / 50 : Rat)
  triodeByDesign := []
  windows := [⟨(6408 / 10000 : Rat), (6657 / 10000 : Rat)⟩, ⟨(1860 / 10000 : Rat), (2048 / 10000 : Rat)⟩, ⟨(8879 / 10000 : Rat), (9084 / 10000 : Rat)⟩, ⟨(6520 / 10000 : Rat), (6546 / 10000 : Rat)⟩]
  rads := [(41 / 1000000 : Rat), (29 / 1000000 : Rat), (16 / 1000000 : Rat), (8 / 1000000 : Rat)]

def gainSpec : NetCheck.GainSpec 4 where
  kind := .loop "M2"
  inverting := false
  min := (120 / 1 : Rat)

def fits : NetCheck.FitTableC 3 := [
  ("M1", [{ coords := [], g0 := [([], (7045761 / 10000000 : Rat))], d0 := [([], (2289063 / 5000000 : Rat))], b0 := [([], (-1954239 / 10000000 : Rat))], hg := (3 / 200 : Rat), hd := (3 / 100 : Rat), hb := (3 / 200 : Rat), terms := [((0, 0, 0), [([], (4698223318967 / 500000000000 : Rat))]), ((1, 0, 0), [([], (78904016582263 / 500000000000 : Rat))]), ((0, 1, 0), [([], (533776356163 / 500000000000 : Rat))]), ((0, 0, 1), [([], (16741468368073 / 500000000000 : Rat))]), ((2, 0, 0), [([], (964249391721677 / 1000000000000 : Rat))]), ((1, 1, 0), [([], (385164991207 / 25000000000 : Rat))]), ((0, 2, 0), [([], (-774983365863 / 1000000000000 : Rat))]), ((1, 0, 1), [([], (201319555326743 / 500000000000 : Rat))]), ((0, 1, 1), [([], (80368095301 / 25000000000 : Rat))]), ((0, 0, 2), [([], (50538986748067 / 1000000000000 : Rat))])], epsI := (65801 / 12500000 : Rat), epsGm := (337885887 / 250000000 : Rat), epsGds := (10570009 / 200000000 : Rat), epsGmb := (319578553 / 1000000000 : Rat) }]),
  ("M2", [{ coords := [], g0 := [([], (1405431 / 2000000 : Rat))], d0 := [([], (1405431 / 2000000 : Rat))], b0 := [([], (-1954239 / 10000000 : Rat))], hg := (3 / 200 : Rat), hd := (3 / 100 : Rat), hb := (3 / 200 : Rat), terms := [((0, 0, 0), [([], (9329807948069 / 1000000000000 : Rat))]), ((1, 0, 0), [([], (31463723168901 / 200000000000 : Rat))]), ((0, 1, 0), [([], (835662424921 / 1000000000000 : Rat))]), ((0, 0, 1), [([], (33378855621007 / 1000000000000 : Rat))]), ((2, 0, 0), [([], (485652312783063 / 500000000000 : Rat))]), ((1, 1, 0), [([], (10877255539223 / 1000000000000 : Rat))]), ((0, 2, 0), [([], (-460214257 / 2000000000 : Rat))]), ((1, 0, 1), [([], (405550416923131 / 1000000000000 : Rat))]), ((0, 1, 1), [([], (226531272313 / 100000000000 : Rat))]), ((0, 0, 2), [([], (25406988097757 / 500000000000 : Rat))])], epsI := (5422479 / 1000000000 : Rat), epsGm := (21505829 / 15625000 : Rat), epsGds := (10108891 / 500000000 : Rat), epsGmb := (20295383 / 62500000 : Rat) }]),
  ("M3", [{ coords := [], g0 := [([], (2293527 / 2000000 : Rat))], d0 := [([], (2293527 / 2000000 : Rat))], b0 := [([], (0 / 1 : Rat))], hg := (3 / 200 : Rat), hd := (3 / 100 : Rat), hb := (3 / 200 : Rat), terms := [((0, 0, 0), [([], (2349070059459 / 250000000000 : Rat))]), ((1, 0, 0), [([], (108486513144589 / 1000000000000 : Rat))]), ((0, 1, 0), [([], (125325215579 / 500000000000 : Rat))]), ((0, 0, 1), [([], (28899401144853 / 1000000000000 : Rat))]), ((2, 0, 0), [([], (418306562838493 / 1000000000000 : Rat))]), ((1, 1, 0), [([], (2725273029127 / 1000000000000 : Rat))]), ((0, 2, 0), [([], (-40138262123 / 500000000000 : Rat))]), ((1, 0, 1), [([], (43379308572839 / 200000000000 : Rat))]), ((0, 1, 1), [([], (549944598179 / 1000000000000 : Rat))]), ((0, 0, 2), [([], (18383994269593 / 500000000000 : Rat))])], epsI := (845893 / 1000000000 : Rat), epsGm := (98807629 / 500000000 : Rat), epsGds := (268191 / 62500000 : Rat), epsGmb := (15621781 / 200000000 : Rat) }]),
  ("M4", [{ coords := [], g0 := [([], (2293527 / 2000000 : Rat))], d0 := [([], (4509303 / 5000000 : Rat))], b0 := [([], (0 / 1 : Rat))], hg := (3 / 200 : Rat), hd := (3 / 100 : Rat), hb := (3 / 200 : Rat), terms := [((0, 0, 0), [([], (9329637255451 / 1000000000000 : Rat))]), ((1, 0, 0), [([], (26936701546627 / 250000000000 : Rat))]), ((0, 1, 0), [([], (150293983241 / 500000000000 : Rat))]), ((0, 0, 1), [([], (28745052819187 / 1000000000000 : Rat))]), ((2, 0, 0), [([], (207708635127191 / 500000000000 : Rat))]), ((1, 1, 0), [([], (3365779139093 / 1000000000000 : Rat))]), ((0, 2, 0), [([], (-129667296819 / 1000000000000 : Rat))]), ((1, 0, 1), [([], (107864199338271 / 500000000000 : Rat))]), ((0, 1, 1), [([], (144993367093 / 200000000000 : Rat))]), ((0, 0, 2), [([], (18300395318219 / 500000000000 : Rat))])], epsI := (169383 / 200000000 : Rat), epsGm := (199266759 / 1000000000 : Rat), epsGds := (1610293 / 250000000 : Rat), epsGmb := (78435021 / 1000000000 : Rat) }]),
  ("M5", [{ coords := [], g0 := [([], (1306549 / 2000000 : Rat))], d0 := [([], (1954239 / 10000000 : Rat))], b0 := [([], (0 / 1 : Rat))], hg := (3 / 200 : Rat), hd := (3 / 100 : Rat), hb := (3 / 200 : Rat), terms := [((0, 0, 0), [([], (9364188366571 / 500000000000 : Rat))]), ((1, 0, 0), [([], (312791179788459 / 1000000000000 : Rat))]), ((0, 1, 0), [([], (938776859593 / 125000000000 : Rat))]), ((0, 0, 1), [([], (9209900365927 / 125000000000 : Rat))]), ((2, 0, 0), [([], (372549086214541 / 200000000000 : Rat))]), ((1, 1, 0), [([], (17022024390251 / 100000000000 : Rat))]), ((0, 2, 0), [([], (-22887621324119 / 500000000000 : Rat))]), ((1, 0, 1), [([], (172563566758553 / 200000000000 : Rat))]), ((0, 1, 1), [([], (19638523057399 / 500000000000 : Rat))]), ((0, 0, 2), [([], (120377322585729 / 1000000000000 : Rat))])], epsI := (3279869 / 125000000 : Rat), epsGm := (1951912603 / 500000000 : Rat), epsGds := (1017222941 / 250000000 : Rat), epsGmb := (1001622297 / 1000000000 : Rat) }]),
  ("MB1", [{ coords := [], g0 := [([], (1306549 / 2000000 : Rat))], d0 := [([], (1306549 / 2000000 : Rat))], b0 := [([], (0 / 1 : Rat))], hg := (3 / 200 : Rat), hd := (3 / 100 : Rat), hb := (3 / 200 : Rat), terms := [((0, 0, 0), [([], (20000490002887 / 1000000000000 : Rat))]), ((1, 0, 0), [([], (167754811308133 / 500000000000 : Rat))]), ((0, 1, 0), [([], (446797986621 / 250000000000 : Rat))]), ((0, 0, 1), [([], (19732364989281 / 250000000000 : Rat))]), ((2, 0, 0), [([], (2043832091220239 / 1000000000000 : Rat))]), ((1, 1, 0), [([], (12190540924059 / 500000000000 : Rat))]), ((0, 2, 0), [([], (-351450829927 / 500000000000 : Rat))]), ((1, 0, 1), [([], (236275220141611 / 250000000000 : Rat))]), ((0, 1, 1), [([], (1128207033179 / 200000000000 : Rat))]), ((0, 0, 2), [([], (16390438275987 / 125000000000 : Rat))])], epsI := (270547 / 25000000 : Rat), epsGm := (709152491 / 250000000 : Rat), epsGds := (28446491 / 500000000 : Rat), epsGmb := (3805573 / 5000000 : Rat) }])]


def gcert : String := "NC2 4 10 6 L 653227389986 195419564704 898139277177 653273047252 0 0 0 0 0 0 0 1001161059942
-29256359926 -4200134531 0 0 0 0 0 0 0 0 6212687357 803684046929 -2397594315 0 0 0 0 0 0 0 0
8617177991 991351346478 -42060590 0 0 0 0 0 0 0 0 0 0 2964800635 0 4714582890 4529202593 4520610393
-4200134531 -2507033077 2585438707 2580533956 -2397594315 -6236252861 45355912 6355814107 -42060590
0 0 0 2964800635 412284440 296491008 164709965 81411295 2 2 2 2 2 2 5887976277 4520668570 3324720744
-4192220545 -1837216124 2580567166 1897875294 -2393076715 -868023620692 6313086338 884665342613
-5854410657 0 0 0 2964800635 188156800730 107406958622 -138189933452203 0 15598513686 10097181605
6063414903568 2"

def gcertT : String := "NC2 4 10 6 L 553227389986 195419564704 898139277177 653273047252 0 0 0 0 0 0 0 1001161059942
-29256359926 -4200134531 0 0 0 0 0 0 0 0 6212687357 803684046929 -2397594315 0 0 0 0 0 0 0 0
8617177991 991351346478 -42060590 0 0 0 0 0 0 0 0 0 0 2964800635 0 4714582890 4529202593 4520610393
-4200134531 -2507033077 2585438707 2580533956 -2397594315 -6236252861 45355912 6355814107 -42060590
0 0 0 2964800635 412284440 296491008 164709965 81411295 2 2 2 2 2 2 5887976277 4520668570 3324720744
-4192220545 -1837216124 2580567166 1897875294 -2393076715 -868023620692 6313086338 884665342613
-5854410657 0 0 0 2964800635 188156800730 107406958622 -138189933452203 0 15598513686 10097181605
6063414903568 2"

open NetCheck NetCheck.Dev.FitPVT

example : checkGCertC fits netlist ranges spec gainSpec gcert = true := by native_decide
example : checkGCertC fits netlist ranges spec gainSpec gcertT = false := by native_decide

/-- The first card's fit with one coordinate `(c, mid, half)`, every exponent list padded. -/
def withCoord (c : Coord 3 × Rat × Rat) (w : FitDataC 3) : FitDataC 3 :=
  { w with
    coords := [c]
    g0 := w.g0.map (fun t => (t.1 ++ [0], t.2))
    d0 := w.d0.map (fun t => (t.1 ++ [0], t.2))
    b0 := w.b0.map (fun t => (t.1 ++ [0], t.2))
    terms := w.terms.map (fun t => (t.1, t.2.map (fun m => (m.1 ++ [0], m.2)))) }

def mapFirst (f : FitDataC 3 → FitDataC 3) : FitTableC 3 → FitTableC 3
  | (nm, [w]) :: rest => (nm, [f w]) :: rest
  | t => t

-- a temperature coordinate with all-zero exponents: the same table, accepted
example : checkGCertC (mapFirst (withCoord (.temp, 6003 / 20, 1)) fits) netlist ranges spec
    gainSpec gcert = true := by native_decide
-- half-width 0
example : fitsOkC (mapFirst (withCoord (.temp, 6003 / 20, 0)) fits) = false := by native_decide
-- an external coordinate that no model list holds
example : ownOk netlist (mapFirst (withCoord (.ext 0, 0, 1)) fits) = false := by native_decide
-- a centre of total degree 2
example : fitsOkC (mapFirst (fun w =>
    { withCoord (.temp, 6003 / 20, 1) w with g0 := [([2], 1)] }) fits) = false := by
  native_decide
-- an exponent list longer than the coordinate list
example : fitsOkC (mapFirst (fun w => { w with g0 := [([0], 1)] }) fits) = false := by
  native_decide
-- duplicate card name
example : fitsOkC (fits ++ fits.take 1) = false := by native_decide
-- the reviewed fitted kind's tag
example : netlist.tagsOk (.named "fit") = false := by native_decide
-- a transfer source in a model list
example : gainModelOkC { netlist with modelN := [.ext 2] }
    { gainSpec with kind := .transfer 2 0 } = false := by native_decide

end FitPVTHand
