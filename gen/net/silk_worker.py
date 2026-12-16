"""Worker run by `silk_import` in the interpreter that has silk installed.

    <silk python> silk_worker.py <deck.sp> <pdk name>

Calls `silk.codegen.load_spice` on a silk-dialect deck and prints one JSON document on stdout:
  {"lossy": bool, "dropped": [...], "redundant": [...], "net_spellings": [...],
   "elements": [{"name", "kind", "nets": {...}, "device", "silk_model", "polarity", "params",
                 "value"/"dc", ...}]}
in deck order, silk's own names (the importer strips the `X` it added to MOS cards). Numbers
are floats of silk's own parse; the importer reads them back as decimals (12 significant
digits). Imports only silk and the standard library. Exit 2 with one line on stderr on any
silk error.
"""
import json
import sys


def main(argv):
    if len(argv) != 3:
        print("usage: silk_worker.py <deck.sp> <pdk>", file=sys.stderr)
        return 2
    deck, pdk_name = argv[1], argv[2]
    try:
        from silk.codegen import load_spice
        from silk.pdk import load_pdk
        pdk = load_pdk(pdk_name)
        module, rep = load_spice(deck, pdk=pdk)
    except Exception as e:  # silk's own messages already name file, line and instance
        print(f"{type(e).__name__}: {e}".replace("\n", " "), file=sys.stderr)
        return 2
    elements = []
    for st in rep["statements"]:
        inst, mi = st["instance"], st["module_instance"]
        rec = {"name": inst, "line": st["lines"][0]}
        if "source" in st:
            src = module.sig_sources_dict[mi]
            rec.update(kind="V" if st["source"] == "VoltageSource" else "I",
                       nets={"p": src.positive, "n": src.negative}, dc=src.dc,
                       extra={k: getattr(src, k) for k in ("ac", "pwl", "pulse", "sine",
                              "exponential", "sffm", "am", "trnoise", "trrandom", "waveform")
                              if getattr(src, k, None) not in (None, 0)})
        else:
            ent = module.elem_dict.get(mi)
            if ent is None:
                rec.update(kind="?", nets=st.get("nets", {}), params={})
            else:
                dev = ent["device"]
                tname = ent["typeName"]
                if tname in ("resistor", "capacitor"):
                    rec.update(kind="R" if tname == "resistor" else "C", nets=dict(dev.nets),
                               value=dev.params.get("value"), params=dict(dev.params))
                else:
                    info = pdk._devices[tname]
                    rec.update(kind="M" if info.spice_prefix.upper().startswith("XM") else "?",
                               nets=dict(dev.nets), device=tname, silk_model=info.pdk_device,
                               polarity=info.polarity,
                               params={k: v for k, v in dev.params.items()})
        elements.append(rec)
    json.dump({"lossy": rep["lossy"], "dropped": rep["dropped_fields"],
               "redundant": rep["redundant_fields"], "net_spellings": rep["net_spellings"],
               "definitions": rep["definitions"], "elements": elements},
              sys.stdout, default=str, sort_keys=True)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
