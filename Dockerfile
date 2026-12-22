# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 The ProveDog Authors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# ProveDog, ready built: Lean v4.36.0, Mathlib at the pinned commit, and every ProveDog library and the
# vectorwriter executable compiled, so `lake build` in the image has nothing left to do.
#
#   docker pull lamastex/provedog:v0.1.0
#   docker run --rm -it lamastex/provedog:v0.1.0 lake build
#   FROM lamastex/provedog:v0.1.0        (as the base of your own image)
#
# To rebuild it, from a checkout of this repository at the tag:
#   docker build --build-arg REVISION=$(git rev-parse HEAD) -t provedog:v0.1.0 .
#
# Two public images, each pinned by digest: Debian, and the toolchain image the Lean v4.36.0 release (with the
# nanoda 0.4.32 checker) and Mathlib's compiled packages come from. Only /opt/lean and /work/.lake are taken from
# the toolchain image; everything else in this image is Debian's packages and this repository's own files.
ARG DEBIAN=docker.io/library/debian:bookworm-slim@sha256:c67e92c8099ba22853ab4cfda7cfb494d253d6012ca82dee98ba8976772af018
ARG TOOLCHAIN=docker.io/vakeworks/iasprovedog@sha256:5916141da802465ddde63d3c892eec12685967baf42e635b2261586877803500

FROM ${TOOLCHAIN} AS toolchain

FROM ${DEBIAN}
ARG VERSION=0.1.0
ARG REVISION=unknown
LABEL org.opencontainers.image.title="ProveDog" \
      org.opencontainers.image.description="ProveDog, machine-checked mathematics in Lean 4, ready built" \
      org.opencontainers.image.version="${VERSION}" \
      org.opencontainers.image.revision="${REVISION}" \
      org.opencontainers.image.source="https://git.vake.works/lamastex/provedog" \
      org.opencontainers.image.licenses="Apache-2.0"

# git: lake reads the packages' checkouts. bubblewrap and a world-writable /run/user: lake's sandbox, for
# `lake check --paranoid` under any --user.
RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git bubblewrap zstd \
 && rm -rf /var/lib/apt/lists/* \
 && mkdir -p -m 1777 /run/user

COPY --from=toolchain /opt/lean /opt/lean
ENV PATH=/opt/lean/bin:${PATH}
RUN lean --version | grep -F "version 4.36.0," \
 && echo "cd99d77b0c6f834867883e6c8d6a76ea303172f36e02f2052d2c65bffacf0867  /opt/lean/bin/nanoda_bin" | sha256sum -c -

WORKDIR /work
COPY --from=toolchain /work/.lake /work/.lake

# This repository's files, by name.
COPY lakefile.toml lake-manifest.json lean-toolchain LICENSE NOTICE AUTHORS README.md CITATION.cff /work/
COPY *.lean /work/
COPY ProveDog /work/ProveDog
COPY ProveDogDefs /work/ProveDogDefs
COPY ProveDogEquiv /work/ProveDogEquiv
COPY ProveDogIndependent /work/ProveDogIndependent
COPY ProveDogStatements /work/ProveDogStatements

# Offline: the packages above are exactly lake-manifest.json's, so nothing is fetched. umask 000 keeps the build
# usable under any --user. The Statements libraries have `sorry` bodies by design: they build with warnings.
# ProveDogIndependent and ProveDogEquiv are not built here: v0.1.0 has no root file for either library, so neither
# builds by name (to be fixed in a later release).
RUN --network=none sh -c 'umask 000 && lake build ProveDogDefs ProveDog ProveDogStatements ProveDogDefsJRSSB \
      ProveDogStatementsJRSSB ProveDogJRSSB ProveDogDefsIAS ProveDogStatementsIAS ProveDogIAS vectorwriter'
