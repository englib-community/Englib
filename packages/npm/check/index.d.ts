/** The path of the compiled checker for this platform; throws when there is none. */
export function path(): string;

/** The platforms with a compiled checker, as `${process.platform}-${process.arch}`. */
export const PLATFORMS: readonly string[];
