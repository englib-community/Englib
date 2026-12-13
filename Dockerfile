# The command-line checker in a container: no Lean, Mathlib or build needed on the machine that
# runs it. Built and tested by .github/workflows/image.yml, which publishes it for each release
# as ghcr.io/englib-community/englib-check:<version>.
#
#   docker build --build-arg ENGLIB_COMMIT="$(git rev-parse HEAD)" -t englib-check .
#   docker run --rm -v "$PWD:/work" englib-check --report certificates/*.json
#
# Paths are read inside the container: mount the folder that holds the certificates on /work
# (the working directory) and name them relative to it. Exit status as scripts/englib-check.

FROM debian:bookworm-slim AS build
RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git python3 \
 && rm -rf /var/lib/apt/lists/*
ENV PATH=/root/.elan/bin:$PATH
WORKDIR /englib
COPY . .
# One step, so that the image layers never hold the whole Mathlib cache: build the checker,
# keep only the files it loads (scripts/prune_checker.py), then move the toolchain to /opt/lean.
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain none \
 && lake exe cache get \
 && lake build Englib.Cert.Check \
 && lake env lean --run scripts/CheckerModules.lean > /tmp/modules.txt \
 && python3 scripts/prune_checker.py /tmp/modules.txt "$(lean --print-prefix)" \
 && cp -a "$(lean --print-prefix)" /opt/lean \
 && find . -mindepth 1 -maxdepth 1 ! -name .lake ! -name CheckCert.lean ! -name scripts \
      ! -name LICENSE ! -name NOTICE ! -name DISCLAIMER.md -exec rm -rf {} + \
 && find scripts -mindepth 1 ! -name englib-check -exec rm -rf {} + \
 && rm -rf /root/.elan /root/.cache \
 && chmod -R a+rX /englib /opt/lean

FROM debian:bookworm-slim
ARG ENGLIB_COMMIT=""
LABEL org.opencontainers.image.source="https://github.com/englib-community/Englib" \
      org.opencontainers.image.description="Englib certificate checker (Lean 4)" \
      org.opencontainers.image.licenses="Apache-2.0"
COPY --from=build /opt/lean /opt/lean
COPY --from=build /englib /englib
ENV LEAN=/opt/lean/bin/lean \
    ENGLIB_COMMIT=$ENGLIB_COMMIT
USER 65534:65534
WORKDIR /work
ENTRYPOINT ["/englib/scripts/englib-check"]
