//! The `englib-check` command: runs the compiled checker with this command line's arguments and
//! exits with its status (0 every certificate verified, 1 one rejected, 2 a usage error).

use std::process::{exit, Command};

fn main() {
    let exe = match englib_check::path() {
        Ok(p) => p,
        Err(e) => {
            eprintln!("{e}");
            exit(2)
        }
    };
    let mut cmd = Command::new(&exe);
    cmd.args(std::env::args_os().skip(1));
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        let e = cmd.exec();
        eprintln!("englib-check: {} did not run: {e}", exe.display());
        exit(2)
    }
    #[cfg(not(unix))]
    match cmd.status() {
        Ok(s) => exit(s.code().unwrap_or(2)),
        Err(e) => {
            eprintln!("englib-check: {} did not run: {e}", exe.display());
            exit(2)
        }
    }
}
