"""Reconstruct the theorem inputs for Lean 4.27.0, using SHA-256 pinned upstream files.
Run with lake env python3 verify.py in a Mathlib 4.27 environment.
Use --local DIR to take the twelve pinned source files from a local folder.
"""
from pathlib import Path
from argparse import ArgumentParser
from hashlib import sha256
from urllib.request import urlopen
import os
import subprocess
import tempfile

pr = "Alexispap/open-math-agents/0ab8b672c64c3d076a6cae6b6e5d7cb43f3d6b54"
ns = "NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2"
sources = {
    "Formal": ("google-deepmind/formal-conjectures/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Millennium/NavierStokes.lean", "7897169c73dcdd7c709264bbc17970e3c609d6f28a116bdd2fb41a76c66efa17"),
    "Outer": (f"{pr}/reductions/{ns}.lean", "2f2a391e89290d8586c6120217baff231e0f1cd8b7fc7a983b23975d6d3810de"),
    "Inner": (f"{pr}/reductions/{ns}.H2.R2.lean", "566b36f445d2811189ee147845c48699414fcd11b75d1e713fa7e5c1061fa876"),
    "Iteration": (f"{pr}/proofs/{ns}.H2.R2.H3.lean", "5ff70ff2aaa858adb695ed4db895d52e7d7c3ae01df2ab184da6df9e2529edd2"),
    "Defs": ("tristanbuckmaster/navier-stokes/ad53419de079eb8f95f60313473374624a348546/lean/Breakdown/Defs.lean", "9765dbbdeb08d76077b087264d3d31c24432fad36a6a8c7f9d0160e60402e8fd"),
}

kernels = {
    "Defs": "9027964ebb9901c00864f69c1c4f21d7cc307eff94df4f8f807e4b81650ed889",
    "HeatKernelBounds": "d6e3b7c7d398232b8df16c02dc9e9c883139fff2141d603f7d5ba666483d3565",
    "KernelConvSup": "ccc7c86b8ef933c1cbfc7e35706b9fd2c481ee4c92ab85266017f24fba675ba5",
    "KernelL1Bound": "90dab95195888de571cb045efe81075ed4fdcdb26100833e98b6ad14a90aed78",
    "KernelStatements": "20f18dd9f75bbc81f4155cff57599f88e78468907687ceab5bd49fc50182adc2",
    "LerayKernelBound": "bacfa7f976b306e85f48b258c91b72ebcb9dc36bb7e92f7b470add0a64f1c6e5",
    "LerayKernelContinuity": "c3ec4fe269739651398a82a730851902d4e19d478664e8d68f1080bec1c342cd",
}
for name, digest in kernels.items():
    sources["CT"+name] = ("tristanbuckmaster/navier-stokes/ad53419de079eb8f95f60313473374624a348546/lean/Breakdown/CertTorus/"+name+".lean", digest)

parser = ArgumentParser(description=__doc__)
parser.add_argument("--local", type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
tmp = tempfile.TemporaryDirectory(prefix="first-record-")
build = Path(tmp.name)
def read(key):
    path, digest = sources[key]
    if args.local:
        data = (args.local / (key + ".lean")).read_bytes()
    else:
        with urlopen("https://raw.githubusercontent.com/" + path, timeout=60) as r:
            data = r.read()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"{key} does not match pinned source")
    return data.decode()

def lines(source, *ranges):
    src = source.splitlines(keepends=True)
    return "\n".join("".join(src[i-1:j]) for i,j in ranges)

imports = """import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Gradient.Basic
"""
# Keep the periodic structures only. Expand notation and use the explicit
# linear-map trace in place of the newer continuous-linear-map shorthand.
fc = read("Formal")
formal = lines(fc, (63,83), (122,123), (135,140), (165,168), (218,236), (263,270))
formal = formal.replace(" EuclideanGeometry", "").replace("ℝ^n", "(EuclideanSpace ℝ (Fin n))")
formal = formal.replace("(fderiv ℝ v x).trace ℝ ((EuclideanSpace ℝ (Fin n)))",
                        "LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ v x).toLinearMap")
formal += "\nend NavierStokes\n"
outer = read("Outer")
prefix = outer[outer.index("/-!"):outer.index("variable {F")].replace(" EuclideanGeometry", "")
prefix = 'local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)\n' + prefix
prefix += "end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2\n"
# Both proofs unchanged apart from their import headers.
inner, iteration = [read(k).split("\n", 1)[1] for k in ("Inner","Iteration")]
ab = lines(read("Defs"),(3,62)) + "\nend Breakdown\nend\n"
out = "\n".join((lines(fc,(1,15)), imports, formal, prefix, inner, iteration, ab))
with (build / "H2Inputs.lean").open("x", encoding="utf-8") as f:
    f.write(out)
print("H2Inputs.lean", sha256(out.encode()).hexdigest())

# Port only the spatial convolution bound, not the numerical certificate.
k = {name:read("CT"+name) for name in kernels}
imports2 = """import H2Inputs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 1400000
"""
def port(x):
    return x.split("\n",1)[1].replace('open Freq\n','')+"\nend\n"
decls = lines(k["Defs"], (5,10),(14,27)) + lines(k["KernelStatements"],(12,17),(27,30),(34,36),(52,60))+"\nend\n"
meas = lines(k["LerayKernelContinuity"],(3,28),(55,85)).replace("private theorem lerayKernel_measurable_all","theorem lerayKernel_measurable_all")+"\nend Internal\nend Breakdown.FarField\nend\n"
body = "\n".join((imports2, decls, port(k['HeatKernelBounds']), port(k['LerayKernelBound']),
                  meas, port(k['KernelL1Bound']), port(k['KernelConvSup'])))
# Two theorem names in the 4.27 API predate the change to finsetSum.
body = body.replace("integrable_finsetSum", "integrable_finset_sum").replace(
    "integral_finsetSum", "integral_finset_sum")
with (build / "Spatial.lean").open("x", encoding="utf-8") as f:
    f.write(body)
print("Spatial.lean", sha256(body.encode()).hexdigest(), flush=True)

# A new module directory for every run. Make relative Lake paths absolute
# before moving to the temporary build directory.
env = os.environ.copy()
paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
env["LEAN_PATH"] = os.pathsep.join([str(build), *paths])
lean = env.get("LEAN", "lean")
version = subprocess.check_output([lean, "--version"], text=True).strip()
print(version, flush=True)
if "version 4.27.0," not in version:
    raise SystemExit("Use Lean and Mathlib 4.27.0.")
checked = 0
modules = ['H2Inputs', 'Spatial', 'Bridge', 'Peak', 'Duhamel', 'Restart', 'Conclusion', 'Heat', 'Slab', 'Mild', 'Endpoint', 'MildDerivative', 'MildSlice', 'MildHeat', 'MildPoisson', 'Pressure', 'PressureLimit', 'Mixed', 'Transfer', 'Identity', 'FirstDifference', 'Local', 'LocalFixed', 'LocalMap', 'LocalRegular', 'Consequences', 'Obstruction', 'Certificate', 'LocalTranslation', 'LocalSmooth', 'LocalSpatial', 'LocalDerivatives', 'MainResult', 'Direct', 'Rate', 'Finite', 'Grid', 'Transverse', 'CompactJets', 'CloseFlow', 'PointBridge', 'Exact', 'Finalist', 'Speed', 'Clock']
for mod in modules:
    src = build / (mod + ".lean")
    if not src.exists():
        src.write_bytes((here / src.name).read_bytes())
    print(mod, sha256(src.read_bytes()).hexdigest(), flush=True)
    proc = subprocess.run(
        [lean, "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-o", mod+".olean", src.name], cwd=build, env=env, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end="", flush=True)
    if proc.returncode:
        raise SystemExit(proc.returncode)
    if "sorryAx" in proc.stdout or "uses 'sorry'" in proc.stdout:
        raise SystemExit("Admitted proof")
    for line in proc.stdout.splitlines():
        if " depends on axioms:" in line:
            if not line.endswith(("[propext, Classical.choice, Quot.sound]", "[propext, Quot.sound]")):
                raise SystemExit("Unexpected dependencies: "+line)
            checked += 1
if checked != 140:
    raise SystemExit(f"Unexpected number of axiom reports: {checked}")
print(f"Completed all {len(modules)} modules. {checked} axiom reports checked.")
tmp.cleanup()
