"""lean-klone: Fast, safe, reusable Lean 4 infrastructure for Hyak Klone."""

from .validation import (
    ValidationError,
    is_gpfs_path,
    is_login_node,
    require_compute_node,
    validate_build_target,
    validate_identifier,
    validate_non_negative_int,
    validate_version_tag,
)

__version__ = "0.1.0"

__all__ = [
    "__version__",
    "ValidationError",
    "is_gpfs_path",
    "is_login_node",
    "require_compute_node",
    "validate_build_target",
    "validate_identifier",
    "validate_non_negative_int",
    "validate_version_tag",
]
