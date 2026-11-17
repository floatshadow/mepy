#!/usr/bin/env python3
"""只格式化/检查本项目源码；clang-tidy 使用 CMake 编译数据库。"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('action', choices=['format', 'format-check', 'tidy'])
parser.add_argument('--build', default='build/release')
parser.add_argument('--jobs', type=int, default=4)
args = parser.parse_args()
name = 'clang-tidy' if args.action == 'tidy' else 'clang-format'
env = 'CLANG_TIDY' if args.action == 'tidy' else 'CLANG_FORMAT'
tool = shutil.which(os.environ.get(env, name))
if not tool:
    parser.error(f'找不到 {name}；安装 LLVM 工具或用 {env} 指定可执行文件')
sources = sorted(p for folder in ['include', 'labs']
                 for p in (ROOT / folder).rglob('*') if p.suffix in {'.hpp', '.cpp'})
if args.action == 'tidy':
    build = (ROOT / args.build).resolve()
    database = build / 'compile_commands.json'
    if not database.exists():
        parser.error('请先运行 cmake --preset release 生成编译数据库')
    # 只检查数据库中实际编译的本地源文件；另一 ISA 用对应工具链单独检查。
    compiled = {Path(entry['file']).resolve() for entry in json.loads(database.read_text())}
    commands = [[tool, '-p', str(build), '--quiet', str(p)] for p in sources if p in compiled]
else:
    flags = ['-i'] if args.action == 'format' else ['--dry-run', '--Werror']
    commands = [[tool, *flags, str(p)] for p in sources]

def run(command):
    result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    return result.returncode, result.stdout

with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
    results = list(pool.map(run, commands))
for _, output in results:
    # clang-tidy 的总数包含被过滤的系统头诊断；保留具体诊断，去掉这个汇总噪声。
    output = '\n'.join(line for line in output.splitlines()
                       if not re.fullmatch(r'\d+ warnings? generated\.', line))
    if output.strip():
        print(output)
print(f'{args.action}：已检查 {len(commands)} 个文件')
raise SystemExit(1 if any(code for code, _ in results) else 0)
