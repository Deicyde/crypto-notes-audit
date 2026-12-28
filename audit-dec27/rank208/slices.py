from pathlib import Path
import subprocess,sys
p="a9d52cd52f439085d5bcb306a8c318cd258878e9"
f="notes/000208-polynomial-fourier-growth/lean/FourierGrowth/Definitions.lean"
s=subprocess.check_output(["git","-C",sys.argv[1],"show",p+":"+f]).decode().splitlines()
print("import Shared.Algebra.MvPolynomial.Functions\nnoncomputable section\nnamespace FourierGrowth\nvariable {ι : Type}")
print("\n".join(s[45:57]))
print("end FourierGrowth\nend")
print(Path(__file__).with_name("Degree.lean").read_text(),end="")
