#!/bin/sh
# run.sh CMD...: 8 threads, lowest priority, hard cap of 1.9 GB of memory
ulimit -v 1900000
export OMP_NUM_THREADS=${T:-8} OMP_WAIT_POLICY=passive OMP_STACKSIZE=2M MALLOC_ARENA_MAX=2
exec nice -n 19 "$@"
