"""One physical rule, extracted from tileviz.atam with immutable C3-style data.

Instance of Tile.ATAM: d=2 or 3, GluePort=optional global glue identity,
nonnegative integer strengths, positive integer temperature. No rotations or detachments.
"""
from .physical import (Glue, TileType, PhysicalSystem, from_description,
                       legal_attachments, validate_transition, validate_trace,
                       validate_word, positive_successors, seed_audit,
                       semantic_hash, policy_hash, validate_assembly, canonicalized, contributions, replay_literal, ReplayValidationError)
