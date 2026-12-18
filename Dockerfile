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
 && apt-get install -y --no-install-recommends binutils ca-certificates curl git \
 && rm -rf /var/lib/apt/lists/*
ENV PATH=/root/.elan/bin:$PATH
WORKDIR /englib
COPY . .
# The checker compiled to one native program (lakefile.toml, `englib-check`): the C code of the
# modules it runs, which import no Mathlib, linked with Lean's runtime (a few MB). It reads no
# `.olean` file when it runs, so the image holds only this program, its licence files and a C
# library. Building it needs Mathlib's sources (a dependency of the package), not its cache.
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain none \
 && lake build englib-check \
 && mkdir -p /out \
 && strip -o /out/englib-check .lake/build/bin/englib-check \
 && cp LICENSE NOTICE DISCLAIMER.md /out/

FROM gcr.io/distroless/cc-debian12:nonroot
ARG ENGLIB_COMMIT=""
LABEL org.opencontainers.image.source="https://github.com/englib-community/Englib" \
      org.opencontainers.image.description="Englib certificate checker (Lean 4)" \
      org.opencontainers.image.licenses="Apache-2.0"
COPY --from=build /out /englib
ENV ENGLIB_COMMIT=$ENGLIB_COMMIT
WORKDIR /work
ENTRYPOINT ["/englib/englib-check"]
