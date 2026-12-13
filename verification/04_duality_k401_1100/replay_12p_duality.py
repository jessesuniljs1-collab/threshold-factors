# Claude replay of three Codex 12P duality certificates with the audited 11A verifier (r11a_cert.run).
import time
from r11a_cert import run
cases = {1001: [-32,-22,-16,-10,-4,-2,4,6,12,14,16],
         1053: [-32,-26,-16,-10,-8,-2,4,6,8,14,16,18],
         1100: [-36,-26,-20,-14,-8,-2,0,6,8,14,16,18,20]}
for k, o in cases.items():
    t = time.time(); res = run(k, o)
    print(k, res[0], res[1], res[2], f"{time.time()-t:.1f}s", flush=True)
