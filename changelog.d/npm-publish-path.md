- Fix: `npm.yml` published `packs/<name>.tgz`, which npm reads as a GitHub repository
  (`user/repo`); it now publishes `./packs/<name>.tgz`, so the npm packages of 0.9.1 can be
  published.
