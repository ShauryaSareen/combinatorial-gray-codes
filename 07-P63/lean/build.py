#!/usr/bin/env python3
"""Build every .lean module of a flat folder in dependency order (standard library only).
usage: build.py FOLDER [--jobs N] [--replay]
Exits non-zero on any error, any forbidden token, or any non-standard axiom reported."""
import concurrent.futures as cf, os, re, subprocess, sys, pathlib, time
root = pathlib.Path(sys.argv[1]).resolve()
jobs = int(sys.argv[sys.argv.index('--jobs')+1]) if '--jobs' in sys.argv else 2
scripts = {'ReplayAll', 'AxiomCheck'}
mods = {p.stem: p for p in root.glob('*.lean') if not p.stem.startswith('Replay') and p.stem not in scripts}
def code(t):  # drop comments and strings before looking for forbidden words
    t = re.sub(r'/-.*?-/', ' ', t, flags=re.S); t = re.sub(r'--.*', ' ', t)
    return re.sub(r'"(\\.|[^"\\])*"', '""', t)
deps = {}
for m, p in mods.items():
    t = p.read_text()
    bad = re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|ofReduceBool)\b', code(t))
    if bad: sys.exit(f'forbidden token {bad.group()} in {m}')
    deps[m] = [d for d in re.findall(r'^import\s+(\S+)', t, flags=re.M) if d in mods]
env = dict(os.environ, LEAN_PATH=str(root))
ok = {'propext', 'Classical.choice', 'Quot.sound'}
def run(args):
    t = time.time(); r = subprocess.run(args, cwd=root, env=env, capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).strip(), time.time() - t
print(run(['lean', '--version'])[1])
done, running, order = set(), {}, []
with cf.ThreadPoolExecutor(jobs) as ex:
    while len(done) < len(mods):
        for m in sorted(mods):
            if m not in done and m not in running.values() and all(d in done for d in deps[m]):
                running[ex.submit(run, ['lean', '-s', '200000', '-o', f'{m}.olean', f'{m}.lean'])] = m
        if not running: sys.exit('import cycle')
        for f in cf.wait(running, return_when=cf.FIRST_COMPLETED)[0]:
            m = running.pop(f); rc, out, dt = f.result()
            print(f'build {m} rc={rc} {dt:.1f}s' + (('\n' + out) if out else ''), flush=True)
            if rc or 'error' in out: sys.exit(f'FAILED {m}')
            for axs in re.findall(r'depends on axioms: \[(.*?)\]', out, flags=re.S):
                extra = {a.strip() for a in axs.split(',')} - ok
                if extra: sys.exit(f'non-standard axioms in {m}: {extra}')
            done.add(m); order.append(m)
print(f'BUILD OK: {len(order)} modules')
if '--replay' in sys.argv:
    # Avoid concurrent reductions of the large four-letter search branches.
    # Each module is replayed over its own imports, in a fresh process.
    for m in order:
        rc,out,dt = run(['lean','-s','200000','--run','ReplayAll.lean',m])
        print(out, flush=True)
        if rc or not out.startswith('replayed '+m+':'):
            sys.exit(f'REPLAY FAILED {m}: {rc}')
    print(f'REPLAY OK: {len(order)} modules')
