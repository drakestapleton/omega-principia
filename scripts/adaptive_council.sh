#!/bin/sh
set -eu
exec sh "$(dirname "$0")/test_adaptive_collider.sh" council-live
