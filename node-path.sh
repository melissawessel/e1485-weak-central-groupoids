#!/bin/sh
# Return the path to a working Node.js executable. An explicit override wins.
set -eu
probe() {
    candidate=$(command -v "$1" 2>/dev/null) || return 1
    "$candidate" -e 'process.exit(Number(process.versions.node.split(".")[0]) >= 16 ? 0 : 1)' \
        >/dev/null 2>&1 || return 1
    printf '%s\n' "$candidate"
}
if [ -n "${NODE:-}" ]; then
    probe "$NODE" && exit 0
    printf '%s\n' 'NODE does not point to a working Node.js 16+ executable.' >&2
    exit 1
fi
for candidate in node nodejs /opt/homebrew/bin/node /usr/local/bin/node \
        "${NVM_DIR:-$HOME/.nvm}"/versions/node/*/bin/node \
        "$HOME"/.volta/bin/node "$HOME"/.local/bin/node \
        /Applications/ChatGPT.app/Contents/Resources/node \
        "${XDG_CACHE_HOME:-$HOME/.cache}"/codex-runtimes/*/dependencies/node/bin/node; do
    probe "$candidate" && exit 0
done
printf '%s\n' 'Install Node.js 16+ or set NODE to its executable path.' >&2
exit 1
