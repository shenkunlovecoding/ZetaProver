"""Shared release and source-root configuration for PA proof catalogs."""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / "library"
NUMBER_THEORY_ROOT = LIBRARY / "nat" / "number_theory"
SET_ROOT = LIBRARY / "set"

PA_CORE_RELEASE = {
    "schema": "zeta-pa-catalog-1",
    "release": "PA-Core 1.0",
    "status": "released",
    "scope": "A0-A8",
    "description": (
        "Kernel-checked statements of the PA-Core library.  Every entry is a "
        "closed theorem replayed by the checker, pinned to the source digests "
        "and to the exact primitive dependency footprint of its export."
    ),
}

PA_NUMBER_THEORY_RELEASE = {
    "schema": "zeta-pa-catalog-1",
    "release": "PA-NumberTheory 1.0",
    "status": "in-progress",
    "scope": "B0-B5",
    "description": (
        "Kernel-checked statements of the PA-NumberTheory library.  The "
        "release status and scope fields identify the covered milestone."
    ),
}


@dataclass(frozen=True)
class CatalogScope:
    name: str
    source_root: Path
    excluded_roots: tuple[Path, ...]
    catalog_path: Path
    index_path: Path
    release: dict[str, str]
    index_title: str

    def includes_source(self, path: Path) -> bool:
        resolved = path.resolve()
        return (resolved.is_relative_to(self.source_root.resolve())
                and not any(resolved.is_relative_to(root.resolve())
                            for root in self.excluded_roots))


PA_CORE = CatalogScope(
    name="pa-core",
    source_root=LIBRARY,
    excluded_roots=(NUMBER_THEORY_ROOT, SET_ROOT, LIBRARY / "foundation", LIBRARY / "math"),
    catalog_path=LIBRARY / "catalog.json",
    index_path=ROOT / "docs" / "pa-library.md",
    release=PA_CORE_RELEASE,
    index_title="PA-Core 1.0 theorem index",
)

PA_NUMBER_THEORY = CatalogScope(
    name="pa-number-theory",
    source_root=NUMBER_THEORY_ROOT,
    excluded_roots=(),
    catalog_path=NUMBER_THEORY_ROOT / "catalog.json",
    index_path=ROOT / "docs" / "pa-number-theory.md",
    release=PA_NUMBER_THEORY_RELEASE,
    index_title="PA-NumberTheory 1.0 theorem index",
)

SCOPES = {
    PA_CORE.name: PA_CORE,
    PA_NUMBER_THEORY.name: PA_NUMBER_THEORY,
}

HEADER_FIELDS = ("schema", "release", "status", "scope")


def scope_for_header(catalog: dict) -> CatalogScope | None:
    """Identify a supported source root from the release header fields."""
    matches = [
        scope for scope in SCOPES.values()
        if all(catalog.get(field) == scope.release[field] for field in HEADER_FIELDS)
    ]
    return matches[0] if len(matches) == 1 else None


def scope_for_catalog_path(path: Path) -> CatalogScope | None:
    """Return the expected scope for an official catalog output path."""
    resolved = path.resolve()
    for scope in SCOPES.values():
        if resolved == scope.catalog_path.resolve():
            return scope
    return None
