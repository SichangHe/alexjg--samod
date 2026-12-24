#!/bin/sh
# samod_verified.rs = the session model and its theorems: model_base.rs + parts 11-19 (no real code). For the code see join.sh.
cd "$(dirname "$0")" && cat model_base.rs part11.rs part11b.rs part13.rs part14.rs part15.rs part16.rs part17.rs part18.rs part19.rs > samod_verified.rs && ./v.sh
