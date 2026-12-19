"""lean-klone: Fast, safe, reusable Lean 4 infrastructure for Hyak Klone."""

from .lsp import (
    LeanLspSession,
    LspCheckResult,
    LspDiagnostic,
)
from .packs import (
    BaseLayerReceipt,
    BaseLayerVerificationReport,
    LayerCompatibilityReport,
    LayeredWorkspace,
    PackagePin,
    PackReceipt,
    RepoPin,
    check_layer_compatibility,
    compose_layered_workspace,
    extract_archive_portable,
    lean_file_to_module,
    load_repo_pins,
    parse_lake_manifest,
    project_source_roots,
    verify_base_layer_tar,
    verify_pack_tar,
)
from .runtime import (
    Runner,
    read_process_tree_pss_bytes,
)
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
    "BaseLayerReceipt",
    "BaseLayerVerificationReport",
    "LayerCompatibilityReport",
    "LayeredWorkspace",
    "LeanLspSession",
    "LspCheckResult",
    "LspDiagnostic",
    "PackReceipt",
    "PackagePin",
    "RepoPin",
    "Runner",
    "ValidationError",
    "check_layer_compatibility",
    "compose_layered_workspace",
    "extract_archive_portable",
    "is_gpfs_path",
    "is_login_node",
    "load_repo_pins",
    "parse_lake_manifest",
    "read_process_tree_pss_bytes",
    "require_compute_node",
    "validate_build_target",
    "validate_identifier",
    "validate_non_negative_int",
    "validate_version_tag",
    "verify_base_layer_tar",
    "verify_pack_tar",
]
