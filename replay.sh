#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake env lean --version
lake build
set --
for source in lean/*.lean
do
    name=${source##*/}
    set -- "$@" "${name%.lean}"
done
lake env leanchecker -v "$@"
lake env lean -DwarningAsError=true checks/Audit.lean
for test in verify_arithmetic_flag_control.py verify_flags.py verify_category_roots.py
do
    "${PYTHON:-python}" -I -S -B "$test"
done
