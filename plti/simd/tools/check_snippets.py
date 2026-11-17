#!/usr/bin/env python3
"""检查章节正文中的代码块与源文件一致。

正文里写作 ```cpp file=scalar.cpp 的代码块，内容必须逐行出现在该文件中
（路径相对于 README 所在目录，比较时忽略行尾空白）。没有 file= 的代码块
是示意或伪代码，不做检查。
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
FENCE = re.compile(r'^```(\S*)(.*)$')


def normalize(lines):
    return '\n'.join(line.rstrip() for line in lines).strip('\n')


def blocks(readme):
    lines = readme.read_text().splitlines()
    i = 0
    while i < len(lines):
        m = FENCE.match(lines[i])
        if m and m.group(1):
            attrs = dict(re.findall(r'(\w+)=(\S+)', m.group(2)))
            start = i + 1
            i += 1
            while i < len(lines) and lines[i].strip() != '```':
                i += 1
            yield start, attrs.get('file'), lines[start:i]
        i += 1


def main():
    errors = 0
    checked = 0
    readmes = [ROOT / 'README.md', *sorted((ROOT / 'labs').glob('*/README.md'))]
    for readme in readmes:
        if not readme.exists():
            continue
        for line, name, body in blocks(readme):
            if not name:
                continue
            checked += 1
            source = readme.parent / name
            where = f'{readme.relative_to(ROOT)}:{line}'
            if not source.exists():
                print(f'{where}: 找不到 {name}')
                errors += 1
                continue
            if normalize(body) not in normalize(source.read_text().splitlines()):
                print(f'{where}: 代码块与 {name} 不一致')
                errors += 1
    print(f'snippets：检查 {checked} 个代码块，{errors} 处不一致')
    return 1 if errors else 0


if __name__ == '__main__':
    sys.exit(main())
