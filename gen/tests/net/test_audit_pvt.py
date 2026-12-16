"""PVT audit tooling: readers from montecarlo.spice text, the frozen band rule on recorded errors."""
from fractions import Fraction

from net import audit_pvt as A


def test_readers_follow_the_montecarlo_text(tmp_path):
    (tmp_path / "critical.spice").write_text(".param lvtox = 0\n.param lvn_x = 0\n.param lvp_y = 0\n.param unused = 0\n")
    (tmp_path / "montecarlo.spice").write_text(
        ".param\n+ sky130_fd_pr__nfet_01v8__toxe_mult = '1 + 0.1*lvtox'\n"
        "+ sky130_fd_pr__nfet_01v8__vth0_diff_3 = '0.01*lvn_x'\n"
        "+ sky130_fd_pr__pfet_01v8__toxe_mult = '1 + 0.1*lvtox'\n"
        "+ sky130_fd_pr__pfet_01v8__u0_diff_7 = 'lvp_y*2'\n"
        "+ sky130_fd_pr__nfet_01v8_lvt__vth0 = 'unused'\n")
    rd, crit = A.mc_readers(tmp_path / "montecarlo.spice", tmp_path / "critical.spice",
                            {"n": "nfet_01v8", "p": "pfet_01v8"})
    assert crit == ["lvtox", "lvn_x", "lvp_y", "unused"]
    assert rd == {"lvtox": {"n", "p"}, "lvn_x": {"n"}, "lvp_y": {"p"}}


def test_band_rule_is_the_frozen_rule():
    ev = {"train": [0.1] * 4, "vertex": [0.2] * 4, "ends": [0.1] * 4, "held_gauss": [0.3] * 4,
          "held_box_face": [0.1] * 4, "dropped_term": [0.05] * 4}
    # max(1.25 * 0.2 + 0.05, 1.25 * 0.3) = max(0.30, 0.375)
    assert A.band_rule(ev) == [Fraction(3, 8)] * 4
    ev["dropped_term"] = [0.2] * 4                       # max(0.45, 0.375)
    assert A.band_rule(ev) == [Fraction(9, 20)] * 4


def _t():
    return {"coords": {"lvtox": {"sigma": 1.1}, "dropped": []},
            "box": {"draws": 314, "inside": 300, "kept": 1},
            "corners": {"fit_sigma": 3, "miss_pct": {"ss": 3.8, "ff": 4.7, "sf": 51.4, "fs": 45.5},
                        "no_fit_within_pct": 10, "no_fit_within": ["sf", "fs"],
                        "rows": [{"card": "ss", "kind": "corner", "n_ua": 4.5853, "n_pct": -35.60,
                                  "p_ua": 3.8899, "p_pct": -34.11},
                                 {"card": "MC nominal", "kind": "mc", "n_ua": 7.1203, "n_pct": 0.0,
                                  "p_ua": 5.9034, "p_pct": 0.0}]}}


def test_a11_figures_are_the_evidence_logs(tmp_path):
    """Review I5: sigma against critical.spice, [box] against holdcountB.log, [corners] against
    directB.log and cornerB_k3.log (joint fits, the unreachable list by the stated threshold)."""
    (tmp_path / "critical.spice").write_text(".param lvtox = 0.0 + MC_PR_SWITCH*AGAUSS(0,1.1,1)\n")
    (tmp_path / "hold.log").write_text("draws 314, kept 300, rejected 14 (4.5 %)\n")
    (tmp_path / "direct.log").write_text(
        "card  n I uA    vs tt    p I uA    vs tt\n"
        "ss corner card                4.5853  -35.60%    3.8899  -34.11%\n"
        "MC nominal                    7.1203   +0.00%    5.9034   +0.00%\n")
    (tmp_path / "corner.log").write_text("".join(
        f"{c} joint k= 3.00 rms 1%  x:+1  | max resid I/gm/gds/gmb: M1:{v}/0.1/0.1/0.1\n"
        for c, v in (("ss", "3.8"), ("ff", "4.7"), ("sf", "51.4"), ("fs", "45.5"))))
    t = _t()
    assert A.sigma_problems(t, tmp_path / "critical.spice") == []
    assert A.box_problems(t, tmp_path / "hold.log") == []
    assert A.corner_problems(t, tmp_path / "direct.log", tmp_path / "corner.log") == []
    t["coords"]["lvtox"]["sigma"] = 1.2
    t["box"]["inside"] = 301
    t["corners"]["rows"][0]["n_ua"] = 4.6
    t["corners"]["miss_pct"]["ss"] = 3.0
    t["corners"]["no_fit_within"] = ["sf"]
    assert A.sigma_problems(t, tmp_path / "critical.spice")
    assert A.box_problems(t, tmp_path / "hold.log")
    p = A.corner_problems(t, tmp_path / "direct.log", tmp_path / "corner.log")
    assert any("row ss" in x for x in p) and any("miss_pct" in x for x in p) \
        and any("no_fit_within" in x for x in p)


def test_evidence_logs_are_found_beside_the_fit_file(tmp_path):
    """The certificate audit calls the PVT audit without --evidence: the logs are then taken from
    `<name>_evidence/` beside `<name>_fit.toml`; with no such directory there is none (A11 fails)."""
    fit = tmp_path / "ota_pvt_fit.toml"
    fit.write_text("")
    assert A.evidence_dir(fit) is None
    (tmp_path / "ota_pvt_evidence").mkdir()
    assert A.evidence_dir(fit) == str(tmp_path / "ota_pvt_evidence")
    assert A.evidence_dir(fit, "elsewhere") == "elsewhere"
    assert A.evidence_dir(tmp_path / "ota_pvt.toml") is None
