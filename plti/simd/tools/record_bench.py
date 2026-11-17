#!/usr/bin/env python3
"""保存 benchmark 原始 JSON、编译命令和当前环境，不推断性能结论。"""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import platform
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--build', default='build/release')
parser.add_argument('--filter', default='count/.*/n:4096/density:50/offset:0/chunks:1$')
parser.add_argument('--repetitions', type=int, default=10)
parser.add_argument('--min-time', default='0.1')
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
build = (root / args.build).resolve()
out = root / 'results' / datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S.%fZ')
out.mkdir(parents=True)

def capture(command):
    try:
        return subprocess.check_output(command, cwd=root, text=True, stderr=subprocess.STDOUT).strip()
    except (OSError, subprocess.CalledProcessError) as error:
        return str(error)

command = [str(build / 'labs/00_environment/ch00_bench'), f'--benchmark_filter={args.filter}',
           f'--benchmark_repetitions={args.repetitions}', f'--benchmark_min_time={args.min_time}',
           '--benchmark_enable_random_interleaving=true', f'--benchmark_out={out / "samples.json"}',
           '--benchmark_out_format=json']
cache = (build / 'CMakeCache.txt').read_text()
compiler = next((line.split('=', 1)[1] for line in cache.splitlines()
                 if line.startswith('CMAKE_CXX_COMPILER:FILEPATH=')), 'c++')
metadata = {'utc': datetime.now(timezone.utc).isoformat(), 'os': platform.platform(),
            'cpu': capture(['lscpu']), 'compiler': capture([compiler, '--version']),
            'revision': capture(['git', 'rev-parse', 'HEAD']),
            'status': capture(['git', 'status', '--short', '--', str(root)]),
            'command': command, 'seed': 0x51ad,
            'scope': 'kernel: 调用、输入读取和计数；初始化/分配在计时外'}
(out / 'environment.json').write_text(json.dumps(metadata, ensure_ascii=False, indent=2))
shutil.copy2(build / 'compile_commands.json', out)
shutil.copy2(build / 'CMakeCache.txt', out)
subprocess.run(command, cwd=root, check=True)
print(f'原始记录：{out}')
