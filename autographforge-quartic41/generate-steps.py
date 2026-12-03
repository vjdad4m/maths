"""Generate bounded kernel checks for the four nontrivial modular convolutions."""
import argparse
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("out",type=Path)
out=p.parse_args().out
out.mkdir(parents=True,exist_ok=True)
for n in range(1,5):
    for k in range(9):
        name=f"QuarticStep{n}Block{k}"
        body=f"""import QuarticBlockIndex
namespace Quartic41
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem step{n}_b{k} : ∀ i : Fin 5,
    convolve (mass 1) (mass {n}) (idx {k} i)=mass {n+1} (idx {k} i) := by
  decide +kernel

end Quartic41
"""
        f=out/(name+".lean")
        if not f.exists() or f.read_text()!=body:
            f.write_text(body)
    body="".join(f"import QuarticStep{n}Block{k}\n" for k in range(9))
    body+=f"""
namespace Quartic41
theorem step{n} : ∀ d : V,convolve (mass 1) (mass {n}) d=mass {n+1} d := by
  apply allBlocks
  intro k i
  fin_cases k
"""
    body+="".join(f"  · exact step{n}_b{k} i\n" for k in range(9))
    body+=f"\n#print axioms step{n}\nend Quartic41\n"
    f=out/(f"QuarticStep{n}.lean")
    if not f.exists() or f.read_text()!=body:
        f.write_text(body)
