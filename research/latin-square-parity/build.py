import concurrent.futures
import os
from pathlib import Path
import re
import subprocess
import sys

out = Path(sys.argv[1]).resolve()
logs = out.parent / "logs"
logs.mkdir(exist_ok=True)
graph = {}


def visit(module):
    source = Path(module.replace(".", "/") + ".lean")
    if module in graph or not source.is_file():
        return
    dependencies = set(re.findall(r"^import ([\w.]+)", source.read_text(), re.M))
    graph[module] = {dep for dep in dependencies if Path(dep.replace(".", "/") + ".lean").is_file()}
    for dep in sorted(graph[module]):
        visit(dep)


def compile_module(module):
    source = Path(module.replace(".", "/") + ".lean")
    output = (out / source).with_suffix(".olean")
    log = logs / (module + ".log")
    dependencies = [(out / (dep.replace(".", "/") + ".olean")) for dep in graph[module]]
    newest_input = max(path.stat().st_mtime_ns for path in [source] + dependencies)
    if module != "Audit" and output.is_file() and output.stat().st_mtime_ns > newest_input:
        return True
    output.parent.mkdir(parents=True, exist_ok=True)
    pending = output.with_suffix(".tmp.olean")
    with log.open("w") as stream:
        status = subprocess.run(["lean", "-o", pending, source], stdout=stream, stderr=subprocess.STDOUT)
    if status.returncode == 0:
        pending.replace(output)
        return True
    if pending.exists():
        pending.unlink()
    if output.exists():
        output.unlink()
    return False


visit("Audit")
print(f"Compiling {len(graph)} modules", flush=True)
completed = set()
failed = set()
remaining = set(graph)
running = {}
workers = int(os.environ.get("LATIN26_JOBS", "8"))
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
    while remaining or running:
        ready = sorted(key for key in remaining if graph[key] <= completed)
        for module in ready:
            if len(running) >= workers:
                break
            remaining.remove(module)
            running[pool.submit(compile_module, module)] = module
        if not running:
            break
        done, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
        for result in done:
            module = running.pop(result)
            if result.result():
                completed.add(module)
                print(f"OK {module}", flush=True)
            else:
                failed.add(module)
                print(f"FAILED {module}", flush=True)
                print((logs / (module + ".log")).read_text(errors="replace"), flush=True)

if failed or remaining:
    print("Blocked modules:", ", ".join(sorted(remaining)), flush=True)
    sys.exit(1)
print((logs / "Audit.log").read_text(), flush=True)
