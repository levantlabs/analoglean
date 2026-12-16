# Evidence logs of the PVT-box fit file `../ota5_unity_w7x_pvt_fit.toml`

ngspice measurements on the Sky130 process Monte Carlo model. They are evidence about the PDK,
not part of any proof. `python -m gen.net.audit_pvt ... --evidence specs/net/ota5_unity_w7x_pvt_evidence`
checks the fit file's `[box]` and `[corners]` records against them (rule A11).

- `holdcountB.log`: seeded Gaussian draws of all Monte Carlo variables; how many had the kept
  coordinates inside the box.
- `directB.log`: drain current of a single W = 7 um, L = 1 um device at 27 C for the corner cards
  and a few Monte Carlo points.
- `cornerB_k3.log`: a local (Levenberg-Marquardt) fit of each corner card by the process variables
  within +-3 sigma; the `joint` rows are the ones the fit file records.
