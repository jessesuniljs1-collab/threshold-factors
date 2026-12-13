"""Claude: Codex's exact verifier (verbatim, bisection count raised to 800) for k = K0..K; prints only k, PASS/FAIL, gamma (12 digits)."""
import sys, time, io, contextlib, traceback
import r7cert_lib_b as R
R.BISECT = 800
K0, K = int(sys.argv[1]), int(sys.argv[2])
for k in range(K0, K + 1):
    buf = io.StringIO(); t0 = time.time()
    try:
        with contextlib.redirect_stdout(buf): R.verify(k)
        z = buf.getvalue().split()[1]; print(f"k={k} PASS gamma={z[:-12]}.{z[-12:]} ({time.time()-t0:.1f}s)", flush=True)
    except AssertionError:
        print(f"k={k} FAIL line {traceback.extract_tb(sys.exc_info()[2])[-1].lineno} ({time.time()-t0:.1f}s)", flush=True)
