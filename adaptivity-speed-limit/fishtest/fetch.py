"""Polite fetcher for the public Fishtest API /api/finished_runs.
Caches each page to raw/page_NNNN.json.gz; never re-fetches a cached page.
At most one request per 2.5 s; stops at MAX_PAGES or on an empty page."""
import gzip, json, os, sys, time, urllib.request
HERE = os.path.dirname(os.path.abspath(__file__))
RAW = os.path.join(HERE, "raw")
URL = "https://tests.stockfishchess.org/api/finished_runs?page={}"
UA = "research-pilot/0.1 (academic, low-rate)"
MAX_PAGES = int(sys.argv[1]) if len(sys.argv) > 1 else 200
last = 0.0
for p in range(1, MAX_PAGES + 1):
    fn = os.path.join(RAW, f"page_{p:04d}.json.gz")
    if os.path.exists(fn):
        continue
    wait = 2.5 - (time.time() - last)
    if wait > 0:
        time.sleep(wait)
    last = time.time()
    req = urllib.request.Request(URL.format(p), headers={"User-Agent": UA})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(req, timeout=60) as r:
                data = r.read()
            break
        except Exception as e:
            print("error", p, e, flush=True); time.sleep(10)
    else:
        sys.exit(f"giving up at page {p}")
    obj = json.loads(data)
    with gzip.open(fn, "wb") as f:
        f.write(data)
    n = len(obj) if isinstance(obj, (list, dict)) else 0
    print(p, n, flush=True)
    if n == 0:
        break
