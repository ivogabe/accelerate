#!/usr/bin/env bash

# Run doctests
#
# The doctest executable must be built using the same version of GHC used to
# build the project.  This script determines the version of GHC using Cabal,
# taking into account any cabal.project.local configuration.  Pass Cabal
# options to this script to customize/override the Cabal configuration.
#
# Usage: tools/doctest.sh [CABAL_OPTIONS]

set -o errexit
set -o nounset
set -o pipefail
#set -o xtrace

##############################################################################
# Configuration

DOCTEST_VERSION="${DOCTEST_VERSION:-0.25.0.2}"

##############################################################################
# Determine project compiler

info="$(cabal -v0 path --compiler-info --output-format=key-value "$@")"
ghc="$(sed -n 's/^compiler-path: //p' <<<"${info}")"
ghc_id="$(sed -n 's/^compiler-id: //p' <<<"${info}")"

if [[ -z "${ghc}" || -z "${ghc_id}" ]]; then
  echo "Could not determine the project compiler" >&2
  exit 1
fi

##############################################################################
# Build doctest

bindir="${PWD}/.bin/doctest-${DOCTEST_VERSION}-${ghc_id}"

if [[ ! -x "${bindir}/doctest" ]] ; then
  cabal install "doctest-${DOCTEST_VERSION}" \
    --ignore-project \
    --with-compiler="${ghc}" \
    --installdir="${bindir}" \
    --overwrite-policy=always
fi

##############################################################################
# Run doctest

cabal repl lib:accelerate "$@" \
  --with-repl="${bindir}/doctest" \
  --repl-options='-w -Wdefault'

# NOTE: Add --build-depends options for any test dependencies if needed.
# Example: --build-depends=hedgehog
