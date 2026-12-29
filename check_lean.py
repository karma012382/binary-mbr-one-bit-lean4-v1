"""Build the three modules in an empty directory, then check their declarations."""
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

src = Path(__file__).resolve().parent / 'lean'
tools = Path(subprocess.check_output(['lean', '--print-prefix'], text=True).strip()) / 'bin'
mods = ['BinaryMBRModel', 'BinaryMBRCode', 'BinaryMBRCountC']
with TemporaryDirectory() as tmp:
    root = Path(tmp)
    env = dict(os.environ, LEAN_PATH=tmp, LEAN_NUM_THREADS='1')
    def run(tool, *args, out=None):
        cmd = [str(tools / (tool + ('.exe' if os.name == 'nt' else ''))), *args]
        r = subprocess.run(cmd, cwd=root, env=env, check=True,
                           stdout=subprocess.PIPE if out is None else out,
                           creationflags=getattr(subprocess, 'BELOW_NORMAL_PRIORITY_CLASS', 0))
        if out is None:
            return r.stdout.decode('utf-8').strip()
    version = run('lean', '--version')
    print(version, flush=True)
    if 'version 4.35.0,' not in version:
        raise RuntimeError('Select Lean 4.35.0')
    names = []
    for mod in mods:
        file = mod + '.lean'
        data = (src / file).read_text(encoding='utf-8')
        (root / file).write_bytes(data.encode())
        names.extend('BinaryMBR.' + n for n in re.findall(r'^(?:def|theorem) (\w+)', data, re.M))
        run('lean', '-j1', '-DwarningAsError=true', '-DautoImplicit=false', '-o', mod+'.olean', file)
    audit = 'import BinaryMBRCode\nimport BinaryMBRCountC\n'
    (root / 'BinaryMBRCheck.lean').write_bytes((audit + ''.join('#print axioms '+n+'\n' for n in names)).encode())
    result = run('lean','-j1','-DwarningAsError=true','-o','BinaryMBRCheck.olean','BinaryMBRCheck.lean')
    if len(set(names)) != 46 or result.count('does not depend on any axioms') != len(names):
        raise RuntimeError(result)
    print(result)
    print(run('leanchecker', '--fresh', 'BinaryMBRCheck'))
    with (root / 'proof.ndjson').open('wb') as f:
        run('leanexport', *mods[1:], '--', *names, out=f)
    print(run('leanchecker', '--from-export', 'proof.ndjson'))
    settings = dict(export_file_path='proof.ndjson', use_stdin=False, num_threads=1,
                    stack_size_bytes=268435456, permitted_axioms=[],
                    unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                    print_axioms=True, print_success_message=True, pp_to_stdout=True)
    (root / 'check.json').write_text(json.dumps(settings), encoding='utf-8')
    print(run('nanoda_bin', 'check.json'))
    print('Lean checks passed. Declarations',len(names),'permitted axioms []')