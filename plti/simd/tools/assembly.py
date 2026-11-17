#!/usr/bin/env python3
"""从 compile_commands.json 复用真实参数导出项目汇编。"""
import argparse
import json
from pathlib import Path
import shlex
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('build', nargs='?', default='build/release')
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
build = (root / args.build).resolve()
output = build / 'assembly'
output.mkdir(parents=True, exist_ok=True)
for entry in json.loads((build / 'compile_commands.json').read_text()):
    source = Path(entry['file']).resolve()
    if not source.is_relative_to(root / 'labs') or 'test' in source.name or source.name == 'bench.cpp':
        continue
    original = entry.get('arguments') or shlex.split(entry['command'])
    command = []
    skip = False
    for item in original:
        if skip:
            skip = False
            continue
        if item in {'-o', '-MF', '-MT', '-MQ'}:
            skip = True
        elif item not in {'-c', '-MD', '-MMD'}:
            command.append(item)
    destination = output / ('_'.join(source.relative_to(root / 'labs').parts) + '.s')
    command += ['-S', '-o', str(destination)]
    subprocess.run(command, cwd=entry['directory'], check=True)
    print(destination)
