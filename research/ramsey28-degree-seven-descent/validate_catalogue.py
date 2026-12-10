"""Validate catalogue membership, including positive controls for both rejections."""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
root=Path(__file__).resolve().parent
cmd=[str(root/'extension_scan.exe'),'--validate-input']
# A complete graph contains a triangle; an empty one contains an independent 8-set.
assert subprocess.run(cmd,input=b'Z'+b'~'*58+b'w\n',capture_output=True).returncode==5
assert subprocess.run(cmd,input=b'Z'+b'?'*59+b'\n',capture_output=True).returncode==6
archive=(root/'r38_27.g6.gz').read_bytes()
assert hashlib.sha256(archive).hexdigest()=='9a2e9723342872c95327c5bc194f5d22764b87f079047bcffcba359abf5cc7b5'
r=subprocess.run(cmd,input=gzip.decompress(archive),capture_output=True,check=True)
assert int(r.stdout)==477142
v={'checked_graphs':int(r.stdout),'conditions':['triangle-free','no independent set of size 8'],'compressed_sha256':hashlib.sha256(archive).hexdigest()}
(root/'catalogue-membership.json').write_text(json.dumps(v,indent=2)+'\n')
print(v)

