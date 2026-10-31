import subprocess, sys, json, time, shutil, hashlib, os
from pathlib import Path
src = Path(sys.argv[1]); work = Path(sys.argv[2]); out = Path(sys.argv[3])
if work.exists(): shutil.rmtree(work)
shutil.copytree(src, work)
jobs = [l.split() for l in sys.argv[4:]]
recs = []
for script in sys.argv[4:]:
    t = time.monotonic()
    h = hashlib.sha256((work/script).read_bytes()).hexdigest()
    try:
        r = subprocess.run([sys.executable, '-I', '-B', str(work/script)], cwd=work, capture_output=True, text=True, timeout=900)
        st = 'PASS' if r.returncode == 0 else 'FAIL'; so, se, rc = r.stdout, r.stderr, r.returncode
    except subprocess.TimeoutExpired as e:
        st, so, se, rc = 'TIMEOUT', str(e.stdout or ''), str(e.stderr or ''), None
    recs.append(dict(script=script, sha256=h, status=st, returncode=rc, seconds=round(time.monotonic()-t,2), stdout_tail=so[-3000:], stderr_tail=se[-2000:]))
    print(script, st, flush=True)
out.write_text(json.dumps(dict(python=sys.version, status='PASS' if all(r['status']=='PASS' for r in recs) else 'FAIL', checks=recs), indent=2))
