import collections
import copy
import functools
import hashlib
import itertools
import json
import operator
import os
import sqlite3
import threading
import time
from dataclasses import dataclass, field

from nacl.exceptions import BadSignatureError
from nacl.signing import SigningKey, VerifyKey

from . import bls
from . import compact
from . import hashsig
from . import hidden
from . import ring as ringmod
from . import sigbatch

def tail(w: int, f: float, k: int) -> float:

    from math import comb
    return sum(comb(w, i) * f ** i * (1 - f) ** (w - i) for i in range(max(0, k), w + 1))

def H(tag: str, *parts) -> bytes:

    h = hashlib.sha512()
    for p in (tag.encode(),) + tuple(p if isinstance(p, bytes) else str(p).encode() for p in parts):
        h.update(len(p).to_bytes(4, "big"))
        h.update(p)
    return h.digest()[:32]

def canon(obj) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()

class Refused(Exception):

    def __init__(self, why: str, evidence=None):
        super().__init__(why)
        self.why, self.evidence = why, evidence

class Silent(Exception):
    pass

class Stopped(Silent):
    pass

class Stall(Exception):
    pass

FIXES_ON = {
    "nullifier": True,
    "epoch_binding": True,
    "all_signers_query_skips": True,
    "verifier_evidence_required": True,
    "verifiers_from_payer_head": True,
    "skip_cap": True,
    "admission": True,
    "beacon_seed": True,
    "deadline": True,
    "exposure_lock": True,
    "consume_quorum": True,
    "proof_of_possession": True,
    "predecessor_acceptance": True,

    "canonical_types": True,
    "output_index": True,
    "opening_acceptance": True,
    "verifier_recheck_folds": True,
    "fold_body_binding": True,
    "derived_skips": True,
    "epoch_current": True,
    "beacon_after_fee": True,
    "fee_credit_locked": True,
    "total_cap": True,
    "evidence_filter": True,
    "tombstone": True,

    "wire_once": True,
    "genesis_pinned": True,

    "burn_boundary": True,
    "account_lifetime": True,

    "verifier_burn_boundary": True,
    "credit_wire_gate": True,
    "recipient_auth": True,
    "positive_outputs": True,

    "owner_auth": True,
    "fold_time_deadline": True,
    "full_value_at_risk": True,
    "credit_own_acceptance": True,
    "abandonment": True,
    "release_same_head": True,

    "atomic_reservation": True,
    "skip_answer_verified": True,
    "release_spent_head": True,

    "defense_same_head": True,
    "defense_procedure": True,

    "release_chain": True,
    "defense_chain": True,
    "burn_defers": True,
    "skip_answer_owner": True,

    "abandon_by_signers": True,

    "release_path": True,

    "burn_timer_durable": True,
    "burn_resolution_kept": True,
    "burn_timer_own_clock": True,
    "collect_past_refusals": True,
    "burn_defense_any_route": True,
    "burn_names_each_pair": True,
    "burn_decided_once": True,
    "collect_checks_each_sig": True,
    "burn_fresh_seats_defended": True,
    "burn_defense_on_receipt": True,
    "collect_signs_checked": True,
    "burn_period_per_seat": True,
    "evidence_canonical": True,
    "skip_query_robust": True,
    "skip_answer_contained": True,
    "collector_contained": True,
    "defense_validated": True,
    "parallel_calls": True,

    "depth_one_rule": True,

    "one_validation": True,

    "collect_minimal": True,

    "evidence_decoded": True,

    "call_deadline": True,

    "consume_deadline": True,

    "skip_query_deadline": True,

    "burn_pending_counts": True,

    "answer_at_sign": True,

    "burn_poll_deadline": True,

    "seat_errors_contained": True,

    "path_snapshot": True,

    "burn_receipt_rule": True,

    "deliver_foldable": True,

    "defense_cap_at_signing": True,

    "receipt_stamp_at_return": True,

    "query_errors_contained": True,

    "sign_snapshot": True,

    "accept_snapshot": True,

    "supplied_registered_first": True,

    "defense_work_bounded": True,

    "poll_retry": True,

    "deliver_store_once": True,

    "bls_key_unique": True,

    "int_bounds": True,

    "timeout_order": True,

    "wires_recorded_shape": True,

    "delivered_no_abandon": True,

    "wire_horizon": True,

    "currency_match": True,

    "release_light": True,

    "deliver_currency": True,

    "wire_recorded_stays": True,

    "defense_by_tenure": True,

    "approve_own_place": True,

    "entry_size": True,

    "burn_by_tenure": True,

    "zk_exact": True,

    "open_exact": True,

    "skips_assigned": True,

    "two_signatures_confess": True,

    "accept_both_signatures": True,

    "wire_both_signatures": True,

    "receipt_by_poll": True,

    "limits_in_dollars": True,

    "sign_key_unique": True,

    "sign_key_sound": True,

    "deliver_price": True,

    "deliver_wires_recorded": True,

    "gf_secret_chains": True,

    "gf_chain_by_key": True,

    "stage1_recommit": True,

    "entry_snapshot": True,

    "seal_kem_only": True,

    "repoll_every_name": True,

    "burn_epochs_excluded": True,

    "windows_in_time": True,

    "open_durable": True,

    "totals_sound": True,

    "skip_query_later_signer": True,

    "evidence_before_storage": True,

    "ring_prev": True,

}

@dataclass
class Params:
    n: int = 75
    m: int = 81
    v: int = 24

    u: int = 20

    chain_cap: int = 10_000
    slash_hold: bool = False

    balanced_ops: int = 0

    release_carried: bool = False

    refund_delay: int = 1

    no_cap: bool = True

    open_fee: int = 1_000_000
    min_fee: int = 10
    fee_rate_bp: float = 20.0
    max_fold: int = 16
    lifetime: int = 64
    epoch_grace: int = 1
    closing_window: int = 2
    payment_cap: int = 1_000_000_000
    fold_window: int = 3
    late_fold: bool = False

    defense_period: int = 2
    stake_margin: float = 0.5
    rotten_bound: float = 1 / 3
    max_depth: int = 400
    call_timeout: float = 10.0

    query_timeout: float = 2.5

    defense_reply_cap: int = 64

    defense_entry_bytes: int = 1_000_000
    request_bytes: int = 4_000_000
    forward_bytes: int = 1_400_000

    fold_depth: int = 360
    unbond_epochs: int = 5

    timeout_margin: float = 0.25
    hidden_amounts: bool = False

    profile: str = "banknote"
    hidden_toll: bool = False

    hidden_toll_rate: tuple = (20, 10_000)
    hidden_toll_bits: int = 30
    hidden_toll_agg: bool = False

    toll_committee: tuple = (32, 17)
    toll_committees: int = 1

    toll_open_lazy: bool = False

    toll_sum_batch: bool = False

    hidden_toll_compact: bool = False

    bal_bits: int = 63

    fc_bits: "int | None" = None

    hidden_tiers: bool = False

    compact_proofs: bool = False

    compact_batch: int = 16

    stage1_floor: int | None = 100_000_000

    pq_seal: bool = False

    pq_seal_from: int = 0
    pq_owner: bool = False

    pq_owner_from: int | None = None

    ots_height: int = 8
    ots_layers: int = 2

    stage1_ask_all: bool = True
    stated_totals: bool = False

    totals_blind: bool = False

    stage1_grace: float | None = 0.0

    batch_signatures: bool = False

    signature_queue: int = 0

    onepass_warm: int | None = None

    onepass_from: int | None = None
    payee_vouch: bool = False

    credit_life: bool = False

    seat_lot: bool = False

    wire_gf_all: bool = False

    strike: bool = False

    strike_draw: int = 500
    strike_need: int = 251
    strike_cap: int = 2
    strike_gap: float = 60.0
    strike_window: float = 60.0

    strike_admit: bool = False

    strike_toll: int = 1
    strike_acct_cap: int = 2
    strike_verifier: bool = False

    place_once: bool = False

    strike_cap_checker: int = 0

    strike_together: bool = False

    restrike: bool = False

    signer_together: bool = False

    restrike_signer: bool = False

    strike_slot: bool = False

    strike_once: bool = False

    ring_stake: bool = False

    ring_fold_guard: bool = False

    ring_out_fold: bool = False

    lapse_head: bool = False

    strike_lapse: bool = False

    strike_vouch: bool = False

    vouch_epoch: bool = False

    funded_counter: bool = False

    counter_limits: bool = False

    counter_cap_usd: int = 10_000

    counter_hidden: bool = False

    auction_drawn: bool = False

    auction_size: int = 128

    auction_cert_bind: bool = False

    auction_double_burn: bool = False

    auction_pool_limits: bool = False

    auction_sum_clear: bool = False

    auction_round_atomic: bool = False

    auction_record_check: bool = False

    counter_round_only: bool = False

    counter_depth_limit: bool = False

    auction_helper_settle: bool = False

    auction_helper_open: bool = False

    counter_head_funds: bool = False

    auction_complaints: bool = False

    auction_cut_back: bool = False

    auction_key_dkg: bool = False

    auction_bind_boxes: bool = False

    strike_wire: bool = False

    rep_skip_query: bool = False

    ring_settle: bool = False

    ring_hidden: bool = False

    ring_expiry: bool = False

    ring_grace: int = 1
    ring_wire_jury: bool = False

    ring_convict_ok: bool = False

    third_band: bool = False

    third_band_top: int = 10_000_000_000
    third_band_window: float = 240.0
    clock_skew: float = 5.0
    sign_epoch: bool = False

    key_rotation: bool = False

    actual_skips: bool = False

    bls_rotation: bool = False

    vouch_k: int | None = None

    epoch_rand: bool = False

    vouch_checkers: bool = False

    payer_convict: bool = False

    delta: float = 0.25
    stop_at_quorum: bool = False

    stop_checkers: bool = False

    distinct_nodes: bool = False

    evidence_lock: bool = False

    payee_lifetime: bool = False

    audit_rate: float = 0.0

    audit_names_checkers: bool = False

    hunt_rate: float = 0.0

    fold_rely: bool = False

    fold_check_mean: float = 2.0

    seed_table: bool = False

    table_cap: int = 0

    fold_release: bool = False

    round_release: bool = False

    release_all_refusals: bool = False

    release_keep_sent: bool = False

    fold_parallel: bool = False

    seed_stale_bound: int = -1

    seed_resign: bool = False

    head_convict: bool = False

    head_release_check: bool = False

    echo_wait: bool = False

    echo_w: float = -1.0
    seed_strike: bool = False

    echo_release: bool = False

    wire_jury: int = 0

    wire_cap: int = 0

    wire_tier: str = ""

    wire_canon: bool = False

    wire_stake_count: bool = False

    wire_cap_86: bool = False

    wire_echo: bool = False

    wire_redraw: bool = False

    wire_head_once: bool = False

    wire_redraws: int = 2
    wire_stake_whole: bool = False

    wire_cap_stakes: bool = False

    pool_outflow: bool = False

    roster_delta: bool = False

    outflow_margin: int = 2

    stake_adapt: bool = False

    stake_adapt_policy: str = "half"
    stake_adapt_target: float = 0.5
    stake_adapt_up: float = 0.5
    stake_adapt_down: float = 0.1
    stake_adapt_rank: str = "third"

    stake_topup_epochs: int = 3

    stake_report_step: float = 0.05
    stake_keep_pool: bool = True

    committee_by_money: bool = False

    committee_policy: str = "loss"

    committee_loss_budget: int = 1_000_000
    committee_coalition: float = 1 / 3
    committee_size_max: int = 512
    stake_epoch_cover: bool = False

    cover_rates: tuple = (("coin", 2.0), ("banknote", 1.0), ("wire", 0.1))

    cover_tail: float = 1e-9
    stall_leak: bool = False

    chain_seed: bool = False

    pq_step_proof: bool = False

    recursive_proof: bool = False

    recursive_lag: "int | None" = 4

    recursive_progress: "int | None" = None

    pq_merkle_blake3: bool = False

    pq_hidden_form: bool = False

    pq_by_account: bool = False

    account_level: bool = False

    tier_pools: bool = False

    counter_draw: bool = False

    pool_inside: bool = False

    node_cons_by_tier: bool = False

    tier_nested: bool = False

    committee_share_small: bool = False

    pool_by_lot: bool = False

    canonical_jury: bool = False

    miss_tally: bool = False

    tally_merge: bool = False

    toll_net: bool = False

    toll_fund_share: float = 0.1

    withdrawal_fund: bool = False

    fund_seed: int = 0

    fund_payouts: bool = False

    fund_whole_epochs: int = 3

    payer_burn: bool = True

    bounty_set: int = 0

    tally_min: int = 2
    tally_consensuses: int = 1
    tally_false_penalty: bool = True

    tally_strike: bool = False

    tally_checker_refute: bool = False

    tally_answer: bool = False

    silence_policy: str = ""

    pause_epochs: int = 2
    stake_return: float = 0.0
    pause_burn: float = 0.0
    stall_min: int = 3
    leak_rate: float = 0.01

    stall_redraw: bool = False

    forgery_no_burn: bool = False

    stall_redraws: int = 4
    stall_rotten: int = -1

    toll_by_jury: bool = False

    double_sign_burn: bool = False

    signer_no_proof: bool = False

    objection_stop: bool = False

    signer_shape: bool = False

    early_check: bool = False

    checker_passon: bool = False

    objection_epoch: bool = False

    passon_epoch: bool = False

    take_epoch: bool = False

    take_head: bool = False

    key_now: bool = False

    key_now_back: int = 1

    refuse_epoch: bool = False

    passon_w: float = -1.0
    passon_cap: float = 60.0
    epoch_seconds: float = 0.0

    slot_late: bool = False

    pop_keep: bool = False

    echo_overlap: bool = False

    miss_reports: bool = False

    miss_min: int = 3
    miss_factor: float = 4.0

    miss_per_seat: bool = False

    caught_close: bool = False

    finder_share: float = 0.5

    board_bounty_apart: bool = False

    pass_digests: bool = False

    echo_concurrent: int = 0

    lawful_optin: bool = False

    caught_return: bool = False

    bounty_anon: bool = False

    bounty_bound: bool = False

    fixes: dict = field(default_factory=lambda: dict(FIXES_ON))

    def __post_init__(self):
        if self.pq_owner_from is not None and (type(self.pq_owner_from) is not int or self.pq_owner_from < 0 or
                                               not self.pq_owner):
            raise ValueError("pq_owner_from is None or a whole number of micro-dollars, and needs pq_owner")
        if not isinstance(self.hidden_tiers, bool) or (self.hidden_tiers and not self.hidden_amounts):
            raise ValueError("hidden_tiers is True or False, and needs hidden_amounts")
        if self.hidden_tiers and getattr(self, "ring_hidden", False):
            raise ValueError("ring_hidden with hidden_tiers: rings settle wires, and wire accounts are open")
        if self.profile in ("banknote_2800", "tiers_2800") and (self.payment_cap != 2_800_000_000 or self.third_band):
            raise ValueError(f"the {self.profile} profile (to $2,800) takes payment_cap $2,800 and no third "
                             "band")
        if not isinstance(self.distinct_nodes, bool):
            raise ValueError("distinct_nodes is True or False")
        if self.miss_reports and not self.seed_table:
            raise ValueError("miss_reports needs seed_table")
        if self.miss_reports and not (type(self.miss_min) is int and self.miss_min >= 1 and self.miss_factor >= 1):
            raise ValueError("miss_reports needs miss_min >= 1 and miss_factor >= 1")
        if not isinstance(self.miss_per_seat, bool) or (self.miss_per_seat and not self.miss_reports):
            raise ValueError("miss_per_seat is True or False, and needs miss_reports")
        if not isinstance(self.fold_release, bool) or (self.fold_release and not self.seed_table):
            raise ValueError("fold_release is True or False, and needs seed_table")
        if not isinstance(self.round_release, bool) or (self.round_release and not self.fold_release):
            raise ValueError("round_release is True or False, and needs fold_release")
        for k in ("release_all_refusals", "release_keep_sent"):
            v = getattr(self, k)
            if not isinstance(v, bool) or (v and not self.round_release):
                raise ValueError(f"{k} is True or False, and needs round_release")
        if not isinstance(self.fold_parallel, bool):
            raise ValueError("fold_parallel is True or False")
        if type(self.seed_stale_bound) is not int or self.seed_stale_bound < -1:
            raise ValueError("seed_stale_bound is a whole number of rounds, -1 for none")
        if not isinstance(self.place_once, bool):
            raise ValueError("place_once is True or False")
        if not isinstance(self.strike_together, bool):
            raise ValueError("strike_together is True or False")
        if not isinstance(self.restrike, bool):
            raise ValueError("restrike is True or False")
        if not isinstance(self.signer_together, bool):
            raise ValueError("signer_together is True or False")
        if not isinstance(self.restrike_signer, bool):
            raise ValueError("restrike_signer is True or False")
        if not isinstance(self.strike_slot, bool):
            raise ValueError("strike_slot is True or False")
        if not isinstance(self.strike_once, bool):
            raise ValueError("strike_once is True or False")
        if type(self.strike_cap_checker) is not int or self.strike_cap_checker < 0:
            raise ValueError("strike_cap_checker is a whole number, 0 for strike_cap")
        if not isinstance(self.seed_strike, bool) or (self.seed_strike and not (self.seed_table and self.strike)):
            raise ValueError("seed_strike is True or False, and needs seed_table and strike")
        if not isinstance(self.seed_resign, bool) or (self.seed_resign and not self.seed_table):
            raise ValueError("seed_resign is True or False, and needs seed_table")
        if type(self.table_cap) is not int or self.table_cap < 0:
            raise ValueError("table_cap is a whole number of micro-dollars, 0 for none")
        if self.seed_table:
            if not isinstance(self.seed_table, bool):
                raise ValueError("seed_table is True or False")
            clash = [k for k in (() if self.seed_strike else ("strike",)) + ("epoch_rand", "seat_lot")
                     if getattr(self, k, False) and not (k == "seat_lot" and self.canonical_jury)]
            if self.balanced_ops or self.vouch_k or self.onepass_warm is not None:
                clash.append("balanced_ops/vouch_k/onepass")
            if clash:
                raise ValueError("seed_table: one table per payment; cannot run with " + ", ".join(clash))
            if not self.fixes.get("beacon_seed", True) or not self.fixes.get("skip_cap", True):
                raise ValueError("seed_table needs the beacon_seed and skip_cap rules on")
        if not isinstance(self.head_convict, bool) or (self.head_convict and not (
                self.payer_convict and self.seed_table and (not self.ring_settle or self.ring_convict_ok))):
            raise ValueError("head_convict is True or False, needs payer_convict and seed_table; with ring_settle it "
                             "needs ring_convict_ok")
        if not isinstance(self.echo_wait, bool) or (self.echo_wait and not self.seed_table) or \
                type(self.echo_w) not in (int, float) or (self.echo_w < 0 and self.echo_w != -1):
            raise ValueError("echo_wait is True or False and needs seed_table; echo_w is -1 or at least 0")
        if not isinstance(self.echo_overlap, bool) or (self.echo_overlap and not self.echo_wait):
            raise ValueError("echo_overlap is True or False, and needs echo_wait")
        if not isinstance(self.pass_digests, bool) or (self.pass_digests and not self.echo_overlap):
            raise ValueError("pass_digests is True or False, and needs echo_overlap")
        if isinstance(self.echo_concurrent, bool) or not isinstance(self.echo_concurrent, int) or \
                not 0 <= self.echo_concurrent <= 1024:
            raise ValueError("echo_concurrent is a whole number from 0 (off) to 1024")
        if type(self.wire_jury) is not int or not (self.wire_jury == 0 or self.wire_jury >= 4):
            raise ValueError("wire_jury is 0 (off) or a jury size of at least 4")
        if type(self.wire_cap) is not int or self.wire_cap < 0 or (self.wire_cap and not self.wire_jury):
            raise ValueError("wire_cap is a whole number of micro-dollars, 0 for none, and needs wire_jury")
        if not isinstance(self.wire_stake_count, bool) or (self.wire_stake_count and not self.wire_jury):
            raise ValueError("wire_stake_count is True or False, and needs wire_jury")
        if not isinstance(self.wire_echo, bool) or (self.wire_echo and not self.wire_jury):
            raise ValueError("wire_echo is True or False, and needs wire_jury")
        if not isinstance(self.wire_head_once, bool):
            raise ValueError("wire_head_once is True or False")
        if not isinstance(self.wire_redraw, bool) or (self.wire_redraw and not self.wire_jury):
            raise ValueError("wire_redraw is True or False, and needs wire_jury")
        if type(self.wire_redraws) is not int or self.wire_redraws < 1:
            raise ValueError("wire_redraws is a whole number of at least 1")
        if not isinstance(self.wire_cap_86, bool) or (self.wire_cap_86 and not self.wire_cap_stakes):
            raise ValueError("wire_cap_86 is True or False, and needs wire_cap_stakes")
        if not isinstance(self.wire_stake_whole, bool) or (self.wire_stake_whole and not self.wire_stake_count):
            raise ValueError("wire_stake_whole is True or False, and needs wire_stake_count")
        if not isinstance(self.wire_canon, bool) or (self.wire_canon and not self.wire_jury):
            raise ValueError("wire_canon is True or False, and needs wire_jury")
        if not isinstance(self.wire_cap_stakes, bool) or (self.wire_cap_stakes and not self.wire_jury):
            raise ValueError("wire_cap_stakes is True or False, and needs wire_jury")
        if self.recursive_proof and not self.pq_step_proof:
            raise ValueError("recursive_proof needs pq_step_proof (the chain is made of its step proofs)")
        if not isinstance(self.pq_hidden_form, bool) or (self.pq_hidden_form and not (
                self.pq_step_proof and self.hidden_amounts and not self.hidden_toll)):
            raise ValueError("pq_hidden_form is True or False, and needs pq_step_proof and hidden_amounts with "
                             "hidden_toll off (recursive/PLAN.md section 40)")
        if not isinstance(self.pq_by_account, bool) or (self.pq_by_account and not self.pq_hidden_form):
            raise ValueError("pq_by_account is True or False, and needs pq_hidden_form")

        if not isinstance(self.account_level, bool) or (self.account_level and not self.pq_step_proof):
            raise ValueError("account_level is True or False, and needs pq_step_proof (recursive/PLAN.md section 46)")
        if self.pq_merkle_blake3 and not self.pq_step_proof:
            raise ValueError("pq_merkle_blake3 needs pq_step_proof (it is the step proof's hash)")
        if self.pq_merkle_blake3 and self.recursive_proof:
            raise ValueError("pq_merkle_blake3 with recursive_proof: the chain circuits fold the Poseidon2 step proof "
                             "(D21); no BLAKE3 verifier in the circuit")
        if self.recursive_lag is not None and (type(self.recursive_lag) is not int or self.recursive_lag < 0):
            raise ValueError("recursive_lag is a whole number of payments, or None for no bound")
        if self.recursive_progress is not None and (type(self.recursive_progress) is not int
                                                    or self.recursive_progress < 1):
            raise ValueError("recursive_progress is a whole number of epochs (at least 1), or None for no rule")
        if not isinstance(self.wire_tier, str) or (self.wire_tier and not (self.wire_jury and self.tier_pools)):
            raise ValueError("wire_tier is a level's name, or empty for off, and needs wire_jury and tier_pools")
        if not isinstance(self.miss_tally, bool) or (self.miss_tally and not self.seed_table) or \
                type(self.tally_min) is not int or self.tally_min < 1 or \
                type(self.tally_consensuses) is not int or self.tally_consensuses < 1 or \
                not isinstance(self.tally_false_penalty, bool):
            raise ValueError("miss_tally is True or False and needs seed_table; tally_min and tally_consensuses "
                             "at least 1")
        if not isinstance(self.tally_strike, bool) or not isinstance(self.tally_checker_refute, bool):
            raise ValueError("tally_strike and tally_checker_refute are True or False")
        if not isinstance(self.tally_answer, bool):
            raise ValueError("tally_answer is True or False")
        if self.silence_policy not in ("", "pause", "expel") or (self.silence_policy and not self.miss_tally) or \
                type(self.pause_epochs) is not int or self.pause_epochs < 1 or \
                type(self.stake_return) not in (int, float) or not 0 <= self.stake_return <= 1 or \
                type(self.pause_burn) not in (int, float) or not 0 <= self.pause_burn <= 1:
            raise ValueError("silence_policy is '', 'pause' or 'expel' and needs miss_tally; pause_epochs at least 1; "
                             "stake_return and pause_burn from 0 to 1")
        if not isinstance(self.stall_leak, bool) or (self.stall_leak and not self.miss_reports) or \
                type(self.stall_min) is not int or self.stall_min < 1 or \
                type(self.leak_rate) not in (int, float) or not 0 < self.leak_rate <= 1:
            raise ValueError("stall_leak is True or False and needs miss_reports; stall_min at least 1; "
                             "leak_rate above 0 and at most 1")
        if not isinstance(self.toll_net, bool) or type(self.toll_fund_share) not in (int, float) or \
                not 0 <= self.toll_fund_share <= 1:
            raise ValueError("toll_net is True or False; toll_fund_share from 0 to 1")
        if not isinstance(self.withdrawal_fund, bool) or type(self.fund_seed) is not int or self.fund_seed < 0:
            raise ValueError("withdrawal_fund is True or False; fund_seed a whole number, 0 or more")
        if not isinstance(self.pool_outflow, bool) or type(self.outflow_margin) is not int or \
                self.outflow_margin < 1:
            raise ValueError("pool_outflow is True or False; outflow_margin a whole number, at least 1")
        if not isinstance(self.fund_payouts, bool) or type(self.fund_whole_epochs) is not int or \
                self.fund_whole_epochs < 1:
            raise ValueError("fund_payouts is True or False; fund_whole_epochs at least 1")
        if not isinstance(self.payer_burn, bool) or type(self.bounty_set) is not int or self.bounty_set < 0:
            raise ValueError("payer_burn is True or False; bounty_set a whole number, 0 or more")
        if not isinstance(self.stall_redraw, bool) or (self.stall_redraw and not self.seed_table) or \
                type(self.stall_redraws) is not int or not 1 <= self.stall_redraws <= 64 or \
                type(self.stall_rotten) is not int or self.stall_rotten < -1 or \
                not isinstance(self.toll_by_jury, bool) or (self.toll_by_jury and not self.toll_net):
            raise ValueError("stall_redraw is True or False and needs seed_table; stall_redraws from 1 to 64; "
                             "toll_by_jury is True or False and needs toll_net")
        if not isinstance(self.double_sign_burn, bool):
            raise ValueError("double_sign_burn is True or False")
        if not isinstance(self.forgery_no_burn, bool) or (self.forgery_no_burn and not self.signer_no_proof):
            raise ValueError("forgery_no_burn is True or False and needs signer_no_proof")
        if type(self.toll_committees) is not int or self.toll_committees < 1 or \
                not isinstance(self.toll_sum_batch, bool) or not isinstance(self.toll_open_lazy, bool):
            raise ValueError("toll_committees is a whole number, at least 1; toll_sum_batch and toll_open_lazy are "
                             "True or False")
        if not isinstance(self.chain_seed, bool) or (self.chain_seed and not self.seed_table):
            raise ValueError("chain_seed is True or False, and needs seed_table")
        if not isinstance(self.tier_pools, bool) or (self.tier_pools and not (self.seed_table and self.distinct_nodes)):
            raise ValueError("tier_pools is True or False, and needs seed_table and distinct_nodes")
        if not isinstance(self.counter_draw, bool):
            raise ValueError("counter_draw is True or False")
        if not isinstance(self.pool_inside, bool) or (self.pool_inside and not self.tier_pools):
            raise ValueError("pool_inside is True or False, and needs tier_pools")
        if not isinstance(self.node_cons_by_tier, bool) or (self.node_cons_by_tier and not self.tier_pools):
            raise ValueError("node_cons_by_tier is True or False, and needs tier_pools")
        for nm in ("tier_nested", "committee_share_small", "pool_by_lot"):
            v = getattr(self, nm)
            if not isinstance(v, bool) or (v and not self.tier_pools):
                raise ValueError(f"{nm} is True or False, and needs tier_pools")
        if not isinstance(self.stake_epoch_cover, bool) or (self.stake_epoch_cover and not (
                self.tier_pools and self.epoch_seconds and self.epoch_seconds > 0)):
            raise ValueError("stake_epoch_cover is True or False, and needs tier_pools and epoch_seconds above 0")
        if not (0.0 < float(self.cover_tail) < 1.0) or any(
                not isinstance(t, str) or isinstance(r, bool) or not isinstance(r, (int, float)) or r < 0
                for t, r in self.cover_rates):
            raise ValueError("cover_tail is between 0 and 1; cover_rates are (tier, payments a second) pairs")
        if not isinstance(self.committee_by_money, bool):
            raise ValueError("committee_by_money is True or False")
        if type(self.committee_size_max) is not int or self.committee_size_max < 1 or \
                type(self.committee_loss_budget) is not int or self.committee_loss_budget < 1 or \
                not (0.0 < float(self.committee_coalition) < 0.5):
            raise ValueError("committee_size_max and committee_loss_budget are whole numbers from 1; "
                             "committee_coalition between 0 and one half")
        if not isinstance(self.canonical_jury, bool) or (self.canonical_jury and not self.chain_seed):
            raise ValueError("canonical_jury is True or False, and needs chain_seed")
        if isinstance(self.epoch_seconds, bool) or not isinstance(self.epoch_seconds, (int, float)) or \
                self.epoch_seconds < 0 or (self.epoch_seconds and self.epoch_seconds < self.call_timeout):

            raise ValueError("epoch_seconds is 0 (off) or a length in seconds at least call_timeout")
        if not isinstance(self.slot_late, bool) or (self.slot_late and not self.seed_table):
            raise ValueError("slot_late is True or False, and needs seed_table")
        if not isinstance(self.pop_keep, bool):
            raise ValueError("pop_keep is True or False")
        if not isinstance(self.early_check, bool) or (self.early_check and not self.signer_no_proof):
            raise ValueError("early_check is True or False, and needs signer_no_proof")
        if not isinstance(self.signer_no_proof, bool) or (self.signer_no_proof and not self.seed_table):
            raise ValueError("signer_no_proof is True or False, and needs seed_table")
        if not isinstance(self.passon_epoch, bool) or (self.passon_epoch and not self.checker_passon):
            raise ValueError("passon_epoch is True or False, and needs checker_passon")
        if not isinstance(self.take_epoch, bool):
            raise ValueError("take_epoch is True or False")
        if not isinstance(self.take_head, bool):
            raise ValueError("take_head is True or False")
        if not isinstance(self.key_now, bool):
            raise ValueError("key_now is True or False")
        if not _int(self.key_now_back) or self.key_now_back < 0:
            raise ValueError("key_now_back is a whole number of epochs, 0 or more")
        if not isinstance(self.refuse_epoch, bool) or (self.refuse_epoch and not self.payer_convict):
            raise ValueError("refuse_epoch is True or False, and needs payer_convict")
        if not isinstance(self.objection_epoch, bool) or \
                (self.objection_epoch and not self.objection_stop):
            raise ValueError("objection_epoch is True or False, and needs objection_stop")
        if not isinstance(self.objection_stop, bool) or (self.objection_stop and not self.signer_no_proof):
            raise ValueError("objection_stop is True or False, and needs signer_no_proof")
        if not isinstance(self.signer_shape, bool) or (self.signer_shape and not self.signer_no_proof):
            raise ValueError("signer_shape is True or False, and needs signer_no_proof")
        if not isinstance(self.checker_passon, bool) or \
                (self.checker_passon and not (self.early_check and self.objection_stop)) or \
                type(self.passon_w) not in (int, float) or (self.passon_w < 0 and self.passon_w != -1) or \
                type(self.passon_cap) not in (int, float) or self.passon_cap <= 0:
            raise ValueError("checker_passon is True or False and needs early_check and objection_stop; passon_w is -1 or "
                             "at least 0; passon_cap is above 0")
        if not isinstance(self.echo_release, bool) or (self.echo_release and not self.echo_wait):
            raise ValueError("echo_release is True or False, and needs echo_wait")
        if not isinstance(self.head_release_check, bool) or (self.head_release_check and not self.head_convict):
            raise ValueError("head_release_check is True or False, and needs head_convict")
        if not isinstance(self.caught_close, bool) or (self.caught_close and not (self.payer_convict and self.seed_table)):
            raise ValueError("caught_close is True or False, and needs payer_convict and seed_table")
        if type(self.finder_share) not in (int, float) or not 0 <= self.finder_share <= 1:
            raise ValueError("finder_share lies in [0, 1]")
        if self.caught_close and not self.finder_share < 1:
            raise ValueError("with caught_close, finder_share lies below 1")
        if not isinstance(self.caught_return, bool) or (self.caught_return and not self.caught_close):
            raise ValueError("caught_return is True or False, and needs caught_close")
        if not isinstance(self.bounty_anon, bool) or (self.bounty_anon and not self.caught_close):
            raise ValueError("bounty_anon is True or False, and needs caught_close")
        if not isinstance(self.bounty_bound, bool) or (self.bounty_bound and not self.bounty_anon):
            raise ValueError("bounty_bound is True or False, and needs bounty_anon")
        if self.ring_expiry and not self.ring_settle:
            raise ValueError("ring_expiry needs ring_settle")
        if not isinstance(self.ring_convict_ok, bool) or (self.ring_convict_ok and not (
                self.ring_settle and self.head_convict)):
            raise ValueError("ring_convict_ok is True or False, and needs ring_settle and head_convict")
        if not isinstance(self.ring_wire_jury, bool) or (self.ring_wire_jury and not (
                self.ring_settle and self.wire_jury)):
            raise ValueError("ring_wire_jury is True or False, and needs ring_settle and wire_jury")
        if self.ring_expiry and getattr(self, "lapse_head", False):
            raise ValueError("ring_expiry with lapse_head is not built (OPEN)")
        if self.ring_expiry and not (type(self.ring_grace) is int and self.ring_grace >= 0):
            raise ValueError("ring_grace must be an integer >= 0")
        if type(self.bal_bits) is not int or self.bal_bits not in (48, 63):
            raise ValueError("bal_bits must be 48 or 63")
        if self.fc_bits is not None and (type(self.fc_bits) is not int or self.fc_bits not in (32, 48, 63) or
                                         self.fc_bits > self.bal_bits):
            raise ValueError("fc_bits is None, or 32, 48 or 63 and no more than bal_bits")
        if not isinstance(self.funded_counter, bool):
            raise ValueError("funded_counter is True or False")
        if not isinstance(self.counter_limits, bool):
            raise ValueError("counter_limits is True or False")
        if self.counter_limits and not self.funded_counter:
            raise ValueError("counter_limits needs funded_counter")
        if type(self.counter_cap_usd) is not int or self.counter_cap_usd <= 0:
            raise ValueError("counter_cap_usd is a whole number of dollars above 0")
        if not isinstance(self.counter_hidden, bool):
            raise ValueError("counter_hidden is True or False")
        if self.counter_hidden and not self.funded_counter:
            raise ValueError("counter_hidden needs funded_counter")
        if not isinstance(self.auction_drawn, bool):
            raise ValueError("auction_drawn is True or False")
        if self.auction_drawn and not self.counter_limits:
            raise ValueError("auction_drawn needs counter_limits")
        if type(self.auction_size) is not int or self.auction_size < 4:
            raise ValueError("auction_size is a whole number of at least 4")
        for k in ("auction_cert_bind", "auction_double_burn"):
            if not isinstance(getattr(self, k), bool):
                raise ValueError(f"{k} is True or False")
        if self.auction_cert_bind and not self.counter_limits:
            raise ValueError("auction_cert_bind needs counter_limits")
        if not isinstance(self.auction_pool_limits, bool):
            raise ValueError("auction_pool_limits is True or False")
        if self.auction_pool_limits and not self.counter_limits:
            raise ValueError("auction_pool_limits needs counter_limits")
        if not isinstance(self.auction_sum_clear, bool):
            raise ValueError("auction_sum_clear is True or False")
        if self.auction_sum_clear and not self.funded_counter:
            raise ValueError("auction_sum_clear needs funded_counter")
        if not isinstance(self.auction_helper_settle, bool):
            raise ValueError("auction_helper_settle is True or False")
        if self.auction_helper_settle and not self.funded_counter:
            raise ValueError("auction_helper_settle needs funded_counter")
        if not isinstance(self.auction_helper_open, bool):
            raise ValueError("auction_helper_open is True or False")
        if self.auction_helper_open and not self.funded_counter:
            raise ValueError("auction_helper_open needs funded_counter")
        if not isinstance(self.counter_head_funds, bool):
            raise ValueError("counter_head_funds is True or False")
        if self.counter_head_funds and not self.funded_counter:
            raise ValueError("counter_head_funds needs funded_counter")
        if not isinstance(self.auction_complaints, bool):
            raise ValueError("auction_complaints is True or False")
        if self.auction_complaints and not (self.funded_counter and self.auction_record_check):
            raise ValueError("auction_complaints needs funded_counter and auction_record_check")
        if not isinstance(self.auction_key_dkg, bool):
            raise ValueError("auction_key_dkg is True or False")
        if self.auction_key_dkg and not self.funded_counter:
            raise ValueError("auction_key_dkg needs funded_counter")
        if not isinstance(self.auction_bind_boxes, bool):
            raise ValueError("auction_bind_boxes is True or False")
        if self.auction_bind_boxes and not self.funded_counter:
            raise ValueError("auction_bind_boxes needs funded_counter")
        if self.auction_bind_boxes and self.counter_hidden:
            raise ValueError("auction_bind_boxes is not combined with counter_hidden (OPEN)")
        if not isinstance(self.auction_cut_back, bool):
            raise ValueError("auction_cut_back is True or False")
        if self.auction_cut_back and not self.funded_counter:
            raise ValueError("auction_cut_back needs funded_counter")
        if not isinstance(self.counter_depth_limit, bool):
            raise ValueError("counter_depth_limit is True or False")
        if self.counter_depth_limit and not self.funded_counter:
            raise ValueError("counter_depth_limit needs funded_counter")
        if not isinstance(self.counter_round_only, bool):
            raise ValueError("counter_round_only is True or False")
        if self.counter_round_only and not self.counter_limits:
            raise ValueError("counter_round_only needs counter_limits")
        for k in ("auction_round_atomic", "auction_record_check"):
            if not isinstance(getattr(self, k), bool):
                raise ValueError(k + " is True or False")
            if getattr(self, k) and not self.funded_counter:
                raise ValueError(k + " needs funded_counter")
        if not isinstance(self.vouch_epoch, bool):
            raise ValueError("vouch_epoch is True or False")
        if self.release_carried and self.strike_vouch:
            raise ValueError("release_carried and strike_vouch cannot both be on")
        if self.balanced_ops:
            if not (type(self.balanced_ops) is int and self.balanced_ops >= 2 and self.m % self.balanced_ops == 0 and
                    self.v % self.balanced_ops == 0):
                raise ValueError("balanced_ops needs m and v to be whole multiples of the number of operators")
            if self.seat_lot:
                raise ValueError("balanced_ops and seat_lot cannot both be on")
            if self.strike:
                raise ValueError("balanced_ops and strike cannot both be on")
        if self.fold_rely and not (type(self.fold_check_mean) in (int, float) and 0 <= self.fold_check_mean <= self.v):
            raise ValueError("fold_check_mean must lie in [0, v]")
        if not isinstance(self.audit_names_checkers, bool) or (self.audit_names_checkers and not self.signer_no_proof):
            raise ValueError("audit_names_checkers is True or False, and needs signer_no_proof")
        for name in ("audit_rate", "hunt_rate"):
            x = getattr(self, name)
            if isinstance(x, bool) or not isinstance(x, (int, float)) or not 0.0 <= x <= 1.0:
                raise ValueError(f"{name} must be a number from 0 to 1")
        if not isinstance(self.payee_lifetime, bool):
            raise ValueError("payee_lifetime is True or False")
        if self.evidence_lock and self.unbond_epochs < self.fold_window + self.defense_period:
            raise ValueError("evidence_lock needs unbond_epochs >= fold_window + defense_period")

        if self.fixes.get("timeout_order", False) and not self.call_timeout > self.query_timeout + self.timeout_margin:
            raise ValueError(f"call_timeout {self.call_timeout} s must exceed query_timeout {self.query_timeout} s "
                             f"plus {self.timeout_margin} s")

    def off(self, *names):
        for n in names:
            assert n in self.fixes, n
            self.fixes[n] = False
        return self

SEED_SLOT_FEE = 1_000
FOLD_RELEASE_TRIES = 2
SEED_PRESETS = {

    "c128": dict(m=35, n=31, v=128, u=86, min_fee=SEED_SLOT_FEE),

    "c130": dict(m=35, n=31, v=130, u=87, min_fee=SEED_SLOT_FEE),

    "c64": dict(m=35, n=31, v=64, u=52, min_fee=SEED_SLOT_FEE, miss_reports=True, miss_per_seat=True),
    "c32": dict(m=35, n=31, v=32, u=26, table_cap=2_800_000_000, min_fee=SEED_SLOT_FEE),

    "j128": dict(m=128, n=86, v=30, u=21, min_fee=SEED_SLOT_FEE, distinct_nodes=True),

    "intro122": dict(m=128, n=86, v=32, u=26, table_cap=2_800_000_000, min_fee=SEED_SLOT_FEE, distinct_nodes=True,
                     echo_wait=True, echo_overlap=True, payer_convict=True, head_convict=True,
                     signer_no_proof=True, signer_shape=True, early_check=True, objection_stop=True,
                     checker_passon=True, chain_seed=True, canonical_jury=True, seat_lot=True,

                     evidence_lock=True, credit_life=True, payee_lifetime=True),

    "intro126": None,
}
SEED_PRESETS["intro126"] = dict(SEED_PRESETS["intro122"], sign_epoch=True,

                                caught_close=True, bounty_anon=True, bounty_bound=True,

                                objection_epoch=True,

                                wire_jury=256, wire_canon=True, wire_cap_stakes=True,

                                wire_stake_count=True,

                                wire_cap_86=True,

                                strike=True, seed_strike=True,

                                miss_tally=True, miss_reports=True, tally_false_penalty=False,

                                tally_strike=True, tally_checker_refute=True,

                                tally_answer=True,

                                passon_epoch=True, refuse_epoch=True,

                                take_epoch=True,

                                take_head=True,

                                tally_merge=True,

                                key_now=True,

                                audit_names_checkers=True,

                                head_release_check=True,

                                epoch_seconds=30.0, pop_keep=True,

                                fold_window=2,

                                pool_outflow=False,

                                roster_delta=True,

                                late_fold=True,

                                slash_hold=True,

                                tier_pools=True,

                                node_cons_by_tier=True,

                                tier_nested=True, committee_share_small=True,

                                pool_by_lot=True,

                                silence_policy="pause",

                                stall_redraw=True,

                                toll_by_jury=True,

                                double_sign_burn=True,

                                counter_draw=False, pool_inside=False,

                                echo_concurrent=16,

                                strike_vouch=True, vouch_epoch=True,

                                strike_verifier=True, place_once=True, strike_cap_checker=13,

                                strike_together=True,

                                strike_slot=True,

                                strike_once=True,

                                restrike=True, restrike_signer=True, strike_cap=29,

                                signer_together=True,

                                ring_settle=True, ring_expiry=True, ring_convict_ok=True, ring_wire_jury=True,

                                wire_echo=True,

                                wire_head_once=True,

                                wire_redraw=True,

                                stake_adapt=True,

                                committee_by_money=True,

                                payment_cap=2_800_000_000, profile="banknote_2800",

                                pq_owner=True, pq_owner_from=100_000_000,

                                funded_counter=True,

                                counter_limits=True,

                                counter_hidden=True,

                                auction_drawn=True,

                                auction_cert_bind=True, auction_double_burn=True,

                                auction_pool_limits=True,

                                auction_sum_clear=True,

                                auction_round_atomic=True,

                                auction_record_check=True,

                                counter_round_only=True,

                                auction_helper_settle=True,

                                auction_helper_open=True,

                                auction_cut_back=True,

                                board_bounty_apart=True,

                                lawful_optin=True,

                                compact_proofs=True,

                                pass_digests=True,

                                withdrawal_fund=True, fund_seed=10 ** 12,

                                fund_payouts=True,

                                payer_burn=False, bounty_set=10 ** 8,

                                toll_net=True,

                                caught_return=True,

                                forgery_no_burn=True)
DEFAULT_PRESET = "intro126"
SIGNER_JURY = (128, 86)

def signer_overlap(P) -> int:

    return 2 * P.n - P.m

SIGNER_JURIES = {
    "v3791": dict(m=35, n=31),
    "v3933": dict(m=128, n=86),

    "v3950": dict(m=128, n=86, echo_wait=True, echo_overlap=True, payer_convict=True, head_convict=True),
}

def seed_preset(name: str, signers: "str | None" = None, **more) -> dict:

    if name not in SEED_PRESETS:
        raise ValueError(f"no seed-table preset {name!r}; presets: {', '.join(SEED_PRESETS)}")
    if signers is not None and signers not in SIGNER_JURIES:
        raise ValueError(f"no signer jury {signers!r}; juries: {', '.join(SIGNER_JURIES)}")
    d = dict(SEED_PRESETS[name], seed_table=True)
    if signers is not None:
        d.update(SIGNER_JURIES[signers])
    d.update(more)

    if d.get("miss_reports") and "miss_per_seat" not in more:
        d["miss_per_seat"] = True
    elif not d.get("miss_reports") and "miss_per_seat" not in more:
        d.pop("miss_per_seat", None)

    if not d.get("miss_tally") and "silence_policy" not in more:
        d.pop("silence_policy", None)

    if not d.get("toll_net") and "toll_by_jury" not in more:
        d.pop("toll_by_jury", None)
    if not d.get("tier_pools"):
        for nm in ("node_cons_by_tier", "tier_nested", "committee_share_small", "pool_by_lot", "pool_inside"):
            if nm not in more:
                d[nm] = False
    return d

def default_params(**more) -> "Params":

    return Params(**seed_preset(DEFAULT_PRESET, **more))

_MISS = object()

def _dict_delta(old: dict, new: dict):

    ch = list(itertools.compress(new, map(operator.ne, new.values(), map(old.get, new, itertools.repeat(_MISS)))))
    added = sum(1 for k in ch if k not in old)
    gone = set() if len(old) == len(new) - added else old.keys() - new.keys()
    return [(k, new[k]) for k in ch], gone

class _StakeBook(dict):

    __slots__ = ("dirty",)

    def __init__(self, *a, **k):
        dict.__init__(self, *a, **k)
        self.dirty = None

    def __setitem__(self, k, v):
        d = self.dirty
        if d is not None:
            d.add(k)
        dict.__setitem__(self, k, v)

    def __delitem__(self, k):
        d = self.dirty
        if d is not None:
            d.add(k)
        dict.__delitem__(self, k)

    def pop(self, k, *a):
        d = self.dirty
        if d is not None:
            d.add(k)
        return dict.pop(self, k, *a)

    def popitem(self):
        k, v = dict.popitem(self)
        if self.dirty is not None:
            self.dirty.add(k)
        return k, v

    def setdefault(self, k, v=None):
        if k not in self and self.dirty is not None:
            self.dirty.add(k)
        return dict.setdefault(self, k, v)

    def update(self, *a, **k):
        o = dict(*a, **k)
        if self.dirty is not None:
            self.dirty.update(o)
        dict.update(self, o)

    def __ior__(self, o):
        self.update(o)
        return self

    def clear(self):
        self.dirty = None
        dict.clear(self)

class Roster:

    def __init__(self):
        self.clock = time.time
        self.epochs: list[dict] = []
        self.stake: dict[str, int] = {}
        self.burned = 0
        self.convicted: dict = {}
        self.account_burned: dict = {}
        self.lock = threading.Lock()
        self.burn_lock = threading.RLock()
        self.evidence_seen, self.evidence_resolved, self.evidence_received = {}, {}, {}
        self.evidence_pending = {}
        self.evidence_returned = {}
        self.evidence_supplying = {}
        self.evidence_inflight, self.evidence_inflight_t = set(), {}
        self.epoch_hooks, self.repoll_keys = [], set()
        self.repoll_due: dict = {}

        self._ranked = {}
        self.counter_draw = False

        self.seat_lot: dict = {}
        self.lot_epoch: dict = {}
        self.beacons: dict = {}
        self.tombstoned: set = set()
        self.bls: list[dict] = []
        self.refused_keys: list = []
        self.epoch_stake: list[dict] = []
        self.beacon_wires: set = set()
        self.beacon_info: dict = {}
        self.account_beacon: dict = {}
        self.beacon_cur: dict = {}
        self.rates = dict(LAB_RATES)
        self.epoch_rates: list = []

        self.batch_signatures = False
        self.sign_key_sound = True
        self.sign_key_holder: dict = {}
        self.tombstone_reepoch = True
        self.burn_by_tenure = True
        self.bond_key: dict = {}
        self.hold = None
        self.operator: dict = {}

        self.past_bonds: dict = {}
        self.burned_bonds: set = set()
        self.hard_epochs = set()
        self.wire_consumed: dict = {}
        self.ring_bodies: dict = {}
        self.ring_of_body: dict = {}
        self.ring_consumed: dict = {}

        self.wire_horizon = None
        self.wire_jury = None
        self.key_rotation = False
        self.announced: dict = {}
        self.rotated: dict = {}
        self.handover: dict = {}
        self.bls_rotation = False
        self.announced_bls: dict = {}
        self.handover_bls: dict = {}
        self.epoch_rand: list = []
        self.epoch_rand_on = False
        self.audit_queue: dict = {}
        self.audit_found: list = []
        self.pop_keep = False
        self.roster_delta = False
        self._delta_bls_in = None
        self.pop_kept: dict = {}

    @property
    def stake(self) -> dict:
        return self._stake

    @stake.setter
    def stake(self, v):
        self._stake = v if isinstance(v, _StakeBook) else _StakeBook(v)
        self._stake.dirty = None

    def new_epoch(self, seats: dict, bls_keys: dict | None = None, require_pop: bool = True,
                  drop_tombstoned: bool = True, unique_keys: bool = True, unique_sign_keys: bool = True) -> int:

        if self.roster_delta and self.epochs and not self.key_rotation:
            e = self._new_epoch_delta(seats, bls_keys, require_pop, drop_tombstoned, unique_keys, unique_sign_keys)
            if e is not None:
                return e
        self._delta_bls_in = None
        if drop_tombstoned:
            seats = {s: vk for s, vk in seats.items() if s not in self.tombstoned}
        seats = {s: (vk.hex() if isinstance(vk, bytes) else vk) for s, vk in seats.items()}
        if self.batch_signatures and self.sign_key_sound:
            for seat in [x for x, k in seats.items() if not sigbatch.key_ok(bytes.fromhex(k))]:
                del seats[seat]
                self.refused_keys.append((len(self.epochs), seat, "signing key is not sound"))
        if self.key_rotation:
            seats = self._rotated_keys(len(self.epochs), seats)
        if unique_sign_keys:
            seats = self._unique_sign_keys(len(self.epochs), seats)
        with self.lock:
            for s, k in seats.items():
                was = self.bond_key.get(s)
                if was not in (None, k) and self.rotated.get((s, k)) != was:
                    self.past_bonds.setdefault((s, was), self.stake.get(s, 0))
                self.bond_key[s] = k
        self.epochs.append(seats)
        self.epoch_rates.append(dict(self.rates))
        e = len(self.epochs) - 1
        self._draw_lots(seats, e)
        self.epoch_rand.append(os.urandom(32))
        reg = {}
        if self.key_rotation and self.bls_rotation:
            bls_keys = self._rotated_bls(e, bls_keys or {})
        for s, (pk, pop) in (bls_keys or {}).items():
            if s not in seats:
                continue
            if self.pop_keep and require_pop and self.pop_kept.get(pk) == pop:
                reg[s] = pk.hex()
                continue
            if require_pop and not bls.pop_ok(pk, pop):
                self.refused_keys.append((e, s, "proof of possession fails"))
                continue
            try:
                bls.decode_pk(pk)
            except bls.BadKey as x:
                self.refused_keys.append((e, s, str(x)))
                continue
            reg[s] = pk.hex()
            if self.pop_keep and require_pop:
                self.pop_kept[bytes(pk)] = bytes(pop)
        if unique_keys:
            reg = self._unique_keys(e, reg)
        self.bls.append(reg)
        self.epoch_stake.append({s: self.stake.get(s, 0) for s in seats})
        if self.roster_delta and not self.key_rotation and isinstance(bls_keys, (dict, type(None))):
            self._delta_bls_in = dict(bls_keys or {})
            self._stake.dirty = set()
        self._epoch_tail(e)
        return e

    def _epoch_tail(self, e: int):
        with self.lock:
            hooks = list(self.epoch_hooks)
        drop = []
        for h in hooks:
            try:
                if not h(e):
                    drop.append(h)
            except Exception:
                drop.append(h)
        if drop:
            with self.lock:
                self.epoch_hooks = [h for h in self.epoch_hooks if h not in drop]
        if self.hold is not None:
            self.hold.sync(e)
        return e

    def issue_beacon(self, P, account: str, wire_fold: dict) -> str:
        cells = getattr(self, "cells", None)
        if cells is not None:
            with cells.hold([account]) as led:
                beacon = self._issue_beacon(P, account, wire_fold)
                cells.take_opening(led, account, beacon, wire_nullifier(wire_fold["wire"]).hex())
                return beacon
        with self.lock:
            return self._issue_beacon(P, account, wire_fold)

    def _issue_beacon(self, P, account: str, wire_fold: dict) -> str:
        w = wire_fold["wire"]
        rate = rate_at(P, self, wire_currency(w), self.current())
        if rate is None:
            raise Refused("opening wire names no known currency")
        if w["payee"] != account or w["amount"] < units_up(P.open_fee, rate):
            raise Refused("no paid opening wire for this account")
        why = consortium_check(self, w, wire_fold["quorum"])
        if why:
            raise Refused(why)
        if P.fixes["currency_match"] and wire_currency(w) not in CURRENCIES:
            raise Refused("opening wire names no known currency")
        if (w["rail"], w["ext_id"]) in self.beacon_wires:
            raise Refused("this wire has already bought a beacon")
        if P.fixes["genesis_pinned"]:
            if account in self.account_beacon:
                raise Refused("this account already has its beacon")
            if wire_nullifier(w).hex() in self.wire_consumed:
                raise Refused("this wire is already consumed")
        self.beacon_wires.add((w["rail"], w["ext_id"]))
        beacon = os.urandom(32).hex()
        self.beacons[beacon] = account
        self.account_beacon[account] = beacon
        self.beacon_info[beacon] = (self.current(), wire_nullifier(w).hex())
        self.beacon_cur[beacon] = wire_currency(w)
        return beacon

    def record_wires(self, P, cert) -> str | None:

        if not P.fixes["wire_once"]:
            return None
        try:
            cert = cert_copy(P, cert)
        except Refused as x:
            return x.why
        why = cert_valid(P, self, cert) or acceptance_ok(P, self, cert, check_wires=False)
        if why:
            return "not a certified, accepted transition: " + why
        binding = fold_binding(P, cert.body["old_head"], binding_digest(cert.body))
        cells = getattr(self, "cells", None)
        if cells is not None:
            wires = [d for d in cert.body["folds"] if d["kind"] == "wire"]
            if not wires:
                return None
            payees = {f["wire"]["payee"] for f in cert.folds or [] if f.get("kind") == "wire"}
            payees.add(cert.body["old_head"]["account"])
            try:
                with cells.hold(payees) as led:
                    return self._record_wires_in(P, cert, binding, led.consumed,
                                                 lambda nul, b: cells.take_wire(led, cert.body["old_head"]["account"],
                                                                                nul, b))
            except Refused as x:
                return x.why
        with self.lock:
            return self._record_wires_in(P, cert, binding, self.wire_consumed, None)

    def _record_wires_in(self, P, cert, binding, consumed, take) -> str | None:

        for d in cert.body["folds"]:
            if d["kind"] == "wire":
                prior = consumed.get(d["nul"])
                if prior is not None and prior != binding.hex():
                    return "wire already consumed by another transition"
                if prior is None and P.fixes["wire_recorded_stays"]:
                    w = next((f["wire"] for f in cert.folds or [] if f.get("kind") == "wire" and
                              wire_nullifier(f["wire"]).hex() == d["nul"]), None)
                    if w is None or not wire_epoch_ok(self, w):
                        return "wire missing, or outside the unbonding period when it was to be recorded"
                if prior is None and getattr(P, "wire_gf_all", False) and P.stage1_floor is not None:
                    why = self._gf_record_vote(P, cert, d["nul"])
                    if why:
                        return why
        for d in cert.body["folds"]:
            if d["kind"] == "wire":
                if take is not None:
                    take(d["nul"], binding.hex())
                self.wire_consumed[d["nul"]] = binding.hex()
        return None

    def record_ring(self, P, ring: dict, bodies: list, proofs: list, sigs: list, prevs: list | None = None) -> str | None:

        if not getattr(P, "ring_settle", False):
            return "ring settlement is off"
        why = ringmod.check_ring(P, ring, bodies, proofs, -1, age=self.age)
        if why:
            return "the ring does not hold: " + why
        dg = ringmod.ring_digest(ring, bodies)
        why = ring_cert_ok(P, self, ring, bodies, sigs, prevs)
        if why:
            return why
        names = [ringmod.ring_nul(ringmod.wire_id(ring["wires"][j]), o) for (j, o), _dst, _n in ring["links"]]
        cells = getattr(self, "cells", None)
        led = cells.ring_ledger if cells is not None else None
        with (led.lock if led is not None else self.lock):
            if getattr(P, "ring_expiry", False) and dg.hex() in self.__dict__.setdefault("ring_expired", {}):
                return "the ring committee recorded this ring's expiry"
            seen = led.consumed if led is not None else self.ring_consumed
            for n in names:
                prior = seen.get(n)
                if prior is not None and prior != dg.hex():
                    return "a ring credit is already consumed by another ring"
            for n in names:
                seen[n] = dg.hex()
                self.ring_consumed[n] = dg.hex()
            if led is not None:
                led.note(self.current(), "ring", dg.hex(), names)
            if getattr(P, "ring_expiry", False):
                self.__dict__.setdefault("ring_recorded", set()).add(dg.hex())
            for i, b in enumerate(bodies):
                self.ring_bodies[body_digest(b).hex()] = ringmod.wire_id(ring["wires"][i])
                self.ring_of_body[body_digest(b).hex()] = dg.hex()
        return None

    def expire_ring(self, P, ring: dict, bodies: list, proofs: list, now: int, sigs: list | None = None,
                    prevs: list | None = None) -> str | None:

        if not getattr(P, "ring_expiry", False):
            return "ring expiry is off"
        why = ringmod.check_ring(P, ring, bodies, proofs, -1, age=self.age)
        if why:
            return "the ring does not hold: " + why
        g = P.ring_grace
        if not any(ringmod.past_deadline(P, dict(w, deadline=w["deadline"] + g), now, self.age) for w in ring["wires"]):
            return "no wire of the ring is past its deadline and the grace"
        if sigs is not None and ring_cert_ok(P, self, ring, bodies, sigs, prevs) is None:
            return "the full set of commits is presented: the committee records the ring, not its expiry"
        dg = ringmod.ring_digest(ring, bodies).hex()
        cells = getattr(self, "cells", None)
        led = cells.ring_ledger if cells is not None else None
        with (led.lock if led is not None else self.lock):
            if dg in self.__dict__.setdefault("ring_recorded", set()):
                return "the ring is recorded"
            exp = self.__dict__.setdefault("ring_expired", {})
            if dg not in exp:
                exp[dg] = now
                if led is not None:
                    led.note(self.current(), "ring-expired", dg)
        return None

    def _gf_record_vote(self, P, cert, nul_hex) -> str | None:

        gf = getattr(self, "gf_vote", None)
        if gf is None:
            return "the consortium cannot check the wire record's Guy Fawkes signatures"
        f = next((f for f in cert.folds or [] if f.get("kind") == "wire" and
                  wire_nullifier(f["wire"]).hex() == nul_hex), None)
        if f is None:
            return "wire missing when it was to be recorded"
        w, q = f["wire"], f.get("quorum") or {}
        e = self.current()
        stake = self.epoch_stake[e] if e < len(self.epoch_stake) else {}
        total = sum(stake.get(s, 0) for s in self.epochs[e])
        yes = 0
        for s in self.epochs[e]:
            both = gf(s, w)
            if consortium_check(self, w, {t: x for t, x in q.items() if t in both}) is None:
                yes += stake.get(s, 0)
        return None if 3 * yes > 2 * total else "the consortium will not record the wire: its Guy Fawkes half does not check"

    def reepoch(self) -> int:

        last, lb = self.epochs[-1], self.bls[-1]
        seats = {s: k for s, k in last.items() if s not in self.tombstoned}
        self.hard_epochs.add(len(self.epochs))
        self.epochs.append(seats)
        self._draw_lots(seats, len(self.epochs) - 1)
        self.epoch_rand.append(os.urandom(32))
        self.epoch_rates.append(dict(self.rates))
        self.bls.append({s: k for s, k in lb.items() if s in seats})
        self.epoch_stake.append({s: self.stake.get(s, 0) for s in seats})
        if self.hold is not None:
            self.hold.sync(len(self.epochs) - 1)
        return len(self.epochs) - 1

    def digest(self, epoch: int) -> str:
        if self.epoch_rand_on:
            return H("roster", epoch, canon(self.epochs[epoch]), canon(self.bls[epoch] if epoch < len(self.bls) else {}),
                     self.rand(epoch)).hex()
        return H("roster", epoch, canon(self.epochs[epoch]), canon(self.bls[epoch] if epoch < len(self.bls) else {})).hex()

    def slot_round(self) -> int:

        with self.lock:
            rounds = self.__dict__.setdefault("slot_rounds", [])
            if not rounds:
                rounds.append(os.urandom(32))
            return len(rounds) - 1

    def slot_value(self, r) -> bytes:

        rounds = self.__dict__.get("slot_rounds", [])
        if type(r) is not int or not 0 <= r < len(rounds):
            raise Refused("seed_table: the slot's table is not drawn yet (its beacon round is not out)")
        return rounds[r]

    def slot_wait(self, r: int) -> None:

        self.slot_round()
        with self.lock:
            rounds = self.__dict__["slot_rounds"]
            while len(rounds) <= r:
                rounds.append(os.urandom(32))

    def rand(self, epoch: int) -> bytes:

        if type(epoch) is not int or not 0 <= epoch < len(self.epoch_rand):
            raise Refused("no randomness for an epoch that does not exist yet")
        return self.epoch_rand[epoch]

    def _new_epoch_delta(self, seats: dict, bls_keys, require_pop, drop_tombstoned, unique_keys, unique_sign_keys):

        prev = self.epochs[-1]
        if self._delta_bls_in is None or (bls_keys is not None and not isinstance(bls_keys, dict)):
            return None
        try:
            if seats == prev:
                diff, gone = (), set()
            else:
                diff, gone = _dict_delta(prev, seats)
            bnew_in = bls_keys or {}
            bsame = bnew_in == self._delta_bls_in
            if bsame:
                bdiff, bgone = (), set()
            else:
                bdiff, bgone = _dict_delta(self._delta_bls_in, bnew_in)
        except TypeError:
            return None
        changed = {s: (vk.hex() if isinstance(vk, bytes) else vk) for s, vk in diff}
        if drop_tombstoned:
            for s in [x for x in self.tombstoned if x in seats]:
                changed.pop(s, None)
                if s in prev:
                    gone.add(s)
        e = len(self.epochs)
        if self.batch_signatures and self.sign_key_sound:
            for seat in [x for x, k in changed.items() if not sigbatch.key_ok(bytes.fromhex(k))]:
                del changed[seat]
                if seat in prev:
                    gone.add(seat)
                self.refused_keys.append((e, seat, "signing key is not sound"))
        for s in list(changed):
            if s in prev:
                gone.add(s)
        if unique_sign_keys:
            ok = self._unique_sign_keys(e, changed)
            for s in changed:
                if s not in ok and s in prev:
                    gone.add(s)
            changed = ok
        with self.lock:
            for s, k in changed.items():
                was = self.bond_key.get(s)
                if was not in (None, k) and self.rotated.get((s, k)) != was:
                    self.past_bonds.setdefault((s, was), self.stake.get(s, 0))
                self.bond_key[s] = k
        new = prev.copy()
        for s in gone:
            if s not in changed:
                new.pop(s, None)
        new.update(changed)
        self.epochs.append(new)
        self.epoch_rates.append(dict(self.rates))
        self._draw_lots(changed, e)
        self.epoch_rand.append(os.urandom(32))

        preg = self.bls[-1] if self.bls else {}
        cand = {s for s, _ in bdiff} | {s for s in changed if s not in preg}

        bin_old, bnow = self._delta_bls_in, (bls_keys or {})
        touched = {bin_old[s][0] for s in bgone | {x for x, _ in bdiff} | gone if s in bin_old}
        touched |= {bnow[s][0] for s, _ in bdiff}
        if touched:
            waiting = (bnow.keys() & new.keys()) - preg.keys()
            cand |= {s for s in waiting if bnow[s][0] in touched}
        reg = preg.copy()
        for s in list(reg):
            if s not in new or s in bgone or s in cand:
                del reg[s]
        fresh = {}
        for s in cand:
            if s not in new or s not in (bls_keys or {}):
                continue
            pk, pop = bls_keys[s]
            if self.pop_keep and require_pop and self.pop_kept.get(pk) == pop:
                fresh[s] = pk.hex()
                continue
            if require_pop and not bls.pop_ok(pk, pop):
                self.refused_keys.append((e, s, "proof of possession fails"))
                continue
            try:
                bls.decode_pk(pk)
            except bls.BadKey as x:
                self.refused_keys.append((e, s, str(x)))
                continue
            fresh[s] = pk.hex()
            if self.pop_keep and require_pop:
                self.pop_kept[bytes(pk)] = bytes(pop)
        if unique_keys and fresh:
            fk = set(fresh.values())
            claims: dict = {}
            for s, k in reg.items():
                if k in fk:
                    claims.setdefault(k, []).append(s)
            for s, k in fresh.items():
                claims.setdefault(k, []).append(s)
            for k, ss in claims.items():
                if len(ss) < 2:
                    continue
                keep = [s for s in ss if preg.get(s) == k]
                for s in ss:
                    if len(keep) == 1 and s == keep[0]:
                        continue
                    reg.pop(s, None)
                    fresh.pop(s, None)
                    self.refused_keys.append((e, s, "key already registered by another seat"))
        reg.update(fresh)
        self.bls.append(reg)
        if not bsame:
            self._delta_bls_in = dict(bls_keys or {})
        sb = self._stake
        pst = self.epoch_stake[-1] if len(self.epoch_stake) == e and e else None
        if sb.dirty is not None and pst is not None:
            st = pst.copy()
            for s in gone:
                if s not in new:
                    st.pop(s, None)
            for s in itertools.chain(changed, sb.dirty):
                if s in new:
                    st[s] = sb.get(s, 0)
                else:
                    st.pop(s, None)
        else:
            st = dict(zip(new, map(sb.get, new, itertools.repeat(0))))
        sb.dirty = set()
        self.epoch_stake.append(st)
        self._epoch_tail(e)
        return e

    def _unique_keys(self, e: int, reg: dict) -> dict:

        prev = self.bls[e - 1] if e >= 1 and e - 1 < len(self.bls) else {}
        holders: dict = {}
        for s, k in reg.items():
            holders.setdefault(k, []).append(s)
        out = dict(reg)
        for k, ss in holders.items():
            if len(ss) < 2:
                continue
            keep = [s for s in ss if prev.get(s) == k]
            for s in ss:
                if len(keep) == 1 and s == keep[0]:
                    continue
                del out[s]
                self.refused_keys.append((e, s, "key already registered by another seat"))
        return out

    def _unique_sign_keys(self, e: int, seats: dict) -> dict:

        claims: dict = {}
        for s, k in seats.items():
            claims.setdefault(k.lower(), []).append(s)
        out = dict(seats)
        for k, ss in claims.items():
            owner = self.sign_key_holder.get(k)
            if owner is None and len(ss) == 1:
                self.sign_key_holder[k] = owner = ss[0]
            for s in ss:
                if s != owner:
                    del out[s]
                    self.refused_keys.append((e, s, "signing key already registered by another seat"))
        return out

    def announce_key(self, seat: str, new_vk: bytes, sig: bytes, for_epoch: int, bls_key=None):

        if not self.key_rotation:
            raise Refused("key rotation is off")
        now = self.current()
        if for_epoch != now + 1:
            raise Refused("a key is announced for the next epoch only")
        cur = self.key(now, seat)
        if cur is None:
            raise Refused("the seat holds no key in the present epoch")
        try:
            cur.verify(rotate_msg(seat, for_epoch, new_vk, bls_key[0] if self.bls_rotation and bls_key else None), sig)
        except Exception:
            raise Refused("the announcement is not signed by the seat's present key")
        if self.bls_rotation:
            if not bls_key or not bls.pop_ok(bls_key[0], bls_key[1]):
                raise Refused("no next BLS key with a proof of possession")
            if self._bls_taken(bls_key[0].hex(), seat, for_epoch):
                raise Refused("that BLS key has been held or announced before")
        h = new_vk.hex()
        with self.lock:
            taken = h in self.sign_key_holder or any(h == k for e in self.epochs for k in e.values()) or \
                any(h == k for x, ks in self.announced.items() for t, k in ks.items() if t != seat or x != for_epoch)
            if taken:
                raise Refused("that key has been held or announced before")
            self.announced.setdefault(for_epoch, {})[seat] = h
            self.rotated[(seat, h)] = cur.encode().hex()
            if self.bls_rotation:
                self.announced_bls.setdefault(for_epoch, {})[seat] = (bls_key[0].hex(), bls_key[1].hex())

    def hand_over(self, seat: str, new_vk: bytes, for_epoch: int, bls_key=None):

        if not self.key_rotation:
            raise Refused("key rotation is off")
        if for_epoch != self.current() + 1:
            raise Refused("a seat is handed over for the next epoch only")
        h = new_vk.hex()
        with self.lock:
            if h in self.sign_key_holder or any(h == k for e in self.epochs for k in e.values()) or \
                    any(h == k for ks in self.announced.values() for k in ks.values()) or \
                    any(h == k for ks in self.handover.values() for k in ks.values()):
                raise Refused("that key has been held or announced before")
            if self.bls_rotation:
                if not bls_key or self._bls_taken(bls_key[0].hex(), seat, for_epoch):
                    raise Refused("the new holder needs a BLS key never held or announced before")
                self.handover_bls.setdefault(for_epoch, {})[seat] = (bls_key[0].hex(), bls_key[1].hex())
                self.announced_bls.get(for_epoch, {}).pop(seat, None)
            self.handover.setdefault(for_epoch, {})[seat] = h
            self.announced.get(for_epoch, {}).pop(seat, None)

    def _rotated_keys(self, e: int, seats: dict) -> dict:

        prev = self.epochs[e - 1] if e >= 1 else {}
        ann = self.announced.get(e, {})
        hand = self.handover.get(e, {})
        out = {}
        for s, k in seats.items():
            if s in hand:
                out[s] = hand[s]
            elif s in prev:
                if s not in ann:
                    self.refused_keys.append((e, s, "no key announced for this epoch"))
                    continue
                out[s] = ann[s]
            else:
                out[s] = k
        return out

    def _bls_taken(self, h: str, seat: str, for_epoch: int) -> bool:

        if any(h in b.values() for b in self.bls):
            return True
        for book in (self.announced_bls, self.handover_bls):
            for x, ks in book.items():
                for t, (k, _) in ks.items():
                    if k == h and (t != seat or x != for_epoch):
                        return True
        return False

    def _rotated_bls(self, e: int, offered: dict) -> dict:

        prev = self.epochs[e - 1] if e >= 1 else {}
        ann, hand = self.announced_bls.get(e, {}), self.handover_bls.get(e, {})
        out = {}
        for s, kp in offered.items():
            if s in hand:
                out[s] = tuple(bytes.fromhex(x) for x in hand[s])
            elif s in prev:
                if s not in ann:
                    self.refused_keys.append((e, s, "no BLS key announced for this epoch"))
                    continue
                out[s] = tuple(bytes.fromhex(x) for x in ann[s])
            elif any(kp[0].hex() in b.values() for b in self.bls):
                self.refused_keys.append((e, s, "BLS key held before"))
            else:
                out[s] = kp
        return out

    def bls_period(self, seat: str, pk_hex: str):

        for e, b in enumerate(self.bls):
            if b.get(seat) == pk_hex:
                return e
        return None

    def key_live(self, k: int, now: int, grace: int) -> bool:

        return k <= now and self.age(k, now) <= grace

    def key_chain(self, seat: str, vk_hex: str) -> list:

        out, k = [vk_hex], vk_hex
        while (seat, k) in self.rotated:
            k = self.rotated[(seat, k)]
            out.append(k)
        return out

    def post_rates(self, rates: dict):

        for c, r in rates.items():
            if c not in CURRENCIES or (c == "USD" and tuple(r) != USD_RATE) or \
                    not (len(r) == 2 and all(_int(x) and x > 0 for x in r)):
                raise ValueError(f"bad rate for {c}")
        self.rates = dict(self.rates, **{c: tuple(r) for c, r in rates.items()})

    def bls_key(self, epoch: int, seat: str):
        k = self.bls[epoch].get(seat) if epoch < len(self.bls) else None
        return bytes.fromhex(k) if k else None

    def key(self, epoch: int, seat: str):
        k = self.epochs[epoch].get(seat)
        return (sigbatch.Key if self.batch_signatures else VerifyKey)(bytes.fromhex(k)) if k else None

    def current(self) -> int:
        return len(self.epochs) - 1

    def age(self, e: int, now: int, on: bool = True) -> int:

        return now - e - (sum(1 for h in list(self.hard_epochs) if e < h <= now) if on else 0)

    def period_now(self, P) -> int:

        return self.current() - (len(self.hard_epochs) if P.fixes["burn_epochs_excluded"] else 0)

    def _draw_lots(self, seats, e: int):

        with self.lock:
            for s in seats:
                if s not in self.seat_lot:
                    self.seat_lot[s] = os.urandom(32)
                    self.lot_epoch[s] = e

    def draw(self, tag: str, head: bytes, epoch: int, count: int, exclude=(), lot_before=None) -> list:

        if self.counter_draw:
            return self._counter_draw(tag, head, epoch, count, exclude, lot_before)
        key = (tag, head, epoch, lot_before)
        ranked = self._ranked.get(key)
        if ranked is None:
            if lot_before is None:
                ranked = sorted(self.epochs[epoch], key=lambda s: H(tag, head, s))
            else:
                pool = [s for s in self.epochs[epoch] if self.lot_epoch.get(s, lot_before + 1) <= lot_before]
                ranked = sorted(pool, key=lambda s: H(tag, head, self.seat_lot[s]))
            if len(self._ranked) > 100_000:
                self._ranked.clear()
            self._ranked[key] = ranked
        return [s for s in ranked if s not in exclude][:count]

    def draw_iter(self, tag: str, head: bytes, epoch: int, lot_before=None, within=None, inside=False):

        if within is not None and not self.counter_draw:
            yield from self._ranked_within(tag, head, epoch, lot_before, within)
            return
        if within is not None and inside:
            pool = self._counter_pool_within(epoch, lot_before, within)
            n, swap = len(pool), {}
            for i in range(n):
                j = i + int.from_bytes(H(tag + "/counter-in", head, i), "big") % (n - i)
                a, b = swap.get(i, i), swap.get(j, j)
                swap[i], swap[j] = b, a
                yield pool[b]
            return
        if within is not None:
            for s in self.draw_iter(tag, head, epoch, lot_before):
                if s in within:
                    yield s
            return
        if not self.counter_draw:
            yield from self.draw(tag, head, epoch, len(self.epochs[epoch]), lot_before=lot_before)
            return
        pool = self._counter_pool(epoch, lot_before)
        n, swap = len(pool), {}
        for i in range(n):
            j = i + int.from_bytes(H(tag + "/counter", head, i), "big") % (n - i)
            a, b = swap.get(i, i), swap.get(j, j)
            swap[i], swap[j] = b, a
            yield pool[b]

    def _ranked_within(self, tag: str, head: bytes, epoch: int, lot_before, within) -> list:

        key = (tag, head, epoch, lot_before, "within", within)
        ranked = self._ranked.get(key)
        if ranked is None:
            if lot_before is None:
                ranked = sorted((s for s in within if s in self.epochs[epoch]), key=lambda s: H(tag, head, s))
            else:
                pool = [s for s in within if s in self.epochs[epoch]
                        and self.lot_epoch.get(s, lot_before + 1) <= lot_before]
                ranked = sorted(pool, key=lambda s: H(tag, head, self.seat_lot[s]))
            if len(self._ranked) > 100_000:
                self._ranked.clear()
            self._ranked[key] = ranked
        return ranked

    def _counter_pool_within(self, epoch: int, lot_before, within) -> list:

        key = ("counter-pool-in", epoch, lot_before, within)
        pool = self._ranked.get(key)
        if pool is None:
            if lot_before is None:
                pool = sorted(s for s in within if s in self.epochs[epoch])
            else:
                pool = sorted((s for s in within if s in self.epochs[epoch]
                               and self.lot_epoch.get(s, lot_before + 1) <= lot_before), key=lambda s: self.seat_lot[s])
            self._ranked[key] = pool
        return pool

    def _counter_pool(self, epoch: int, lot_before=None) -> list:

        key = ("counter-pool", epoch, lot_before)
        pool = self._ranked.get(key)
        if pool is None:
            if lot_before is None:
                pool = sorted(self.epochs[epoch])
            else:
                pool = sorted((s for s in self.epochs[epoch] if self.lot_epoch.get(s, lot_before + 1) <= lot_before),
                              key=lambda s: self.seat_lot[s])
            self._ranked[key] = pool
        return pool

    def _counter_draw(self, tag: str, head: bytes, epoch: int, count: int, exclude=(), lot_before=None) -> list:

        ex = set(exclude)
        picks = self._counter_prefix(tag, head, epoch, lot_before, count + len(ex))
        out = []
        for s in picks:
            if len(out) >= count:
                break
            if s not in ex:
                out.append(s)
        return out

    def _counter_prefix(self, tag: str, head: bytes, epoch: int, lot_before, need: int) -> list:

        pool = self._counter_pool(epoch, lot_before)
        n = len(pool)
        need = min(need, n)
        key = ("counter-draw", tag, head, epoch, lot_before)
        got = self._ranked.get(key)
        if got is not None and len(got) >= need:
            return got
        m = min(n, max(need, 2 * len(got))) if got else need
        swap, picks = {}, []
        for i in range(m):
            j = i + int.from_bytes(H(tag + "/counter", head, i), "big") % (n - i)
            a, b = swap.get(i, i), swap.get(j, j)
            swap[i], swap[j] = b, a
            picks.append(pool[b])
        if len(self._ranked) > 100_000:
            self._ranked.clear()
        self._ranked[key] = picks
        return picks

def head_seed(P, head: dict, roster=None) -> bytes:

    if getattr(P, "seed_table", False):
        if head.get("genesis"):
            return H("seed-table", head["account"], head["index"], head["beacon"])
        if getattr(P, "chain_seed", False):
            from . import chainseed
            if roster is None:
                raise Refused("chain_seed: the draw needs the certificates seen")
            return chainseed.seed(P, roster, head)
        r = head.get("round")
        if type(r) is not int or r < 0:
            raise Refused("seed_table: the head records no round of its purchase")
        if roster is None:
            raise Refused("seed_table: the draw needs the roster's slot beacon")
        return H("seed-table", head["account"], head["index"], head["beacon"], r, roster.slot_value(r + 1))
    if P.fixes["beacon_seed"]:
        if getattr(P, "epoch_rand", False):
            if roster is None:
                raise Refused("epoch randomness is on: the draw needs the roster")
            return H("seed", head["account"], head["index"], head["beacon"], roster.rand(head["epoch"]))
        return H("seed", head["account"], head["index"], head["beacon"])
    return head_digest(head)

def lot_bound(P, roster, head: dict):
    if not P.seat_lot:
        return None
    info = roster.beacon_info.get(head.get("beacon")) if isinstance(head.get("beacon"), str) else None
    if info is None:
        raise Refused("the account's beacon is unknown, so its seats cannot be bounded")
    return info[0]

def check_epoch(P, roster, head: dict) -> int:
    if not P.fixes["epoch_binding"]:
        return roster.current()
    e = head["epoch"]
    if type(e) is not int or not 0 <= e <= roster.current():
        raise Refused("head names an epoch that does not exist")
    return e

def key_epoch(P, roster, body: dict) -> int:

    if not getattr(roster, "key_rotation", False):
        return check_epoch(P, roster, body["old_head"])
    ne = body["new_head"]["epoch"]
    if type(ne) is not int or not 0 <= ne <= roster.current():
        raise Refused("the new head names an epoch that does not exist")
    return ne

def same_holder(roster, seat: str, e1: int, e2: int) -> bool:

    try:
        k1, k2 = roster.epochs[e1].get(seat), roster.epochs[e2].get(seat)
    except (IndexError, TypeError):
        return False
    if k1 is None or k2 is None:
        return False
    if k1 == k2:
        return True
    return k1 in roster.key_chain(seat, k2) if e1 <= e2 else k2 in roster.key_chain(seat, k1)

def fate_key_epoch(P, roster, body: dict) -> int:

    if not getattr(roster, "key_rotation", False):
        return check_epoch(P, roster, body["old_head"])
    return key_epoch(P, roster, body)

def new_form(P, roster, head: dict) -> bool:

    return P.onepass_warm is not None and P.onepass_from is not None and not head.get("genesis") and \
        head["epoch"] >= P.onepass_from and \
        roster.age(P.onepass_warm, head["epoch"]) > P.fold_window + P.epoch_grace

def balanced_places(P, roster, head: dict, e: int) -> tuple:

    ops = P.balanced_ops
    k, j = P.m // ops, P.v // ops
    seed = head_seed(P, head, roster)
    key = ("balanced", seed, e, ops, k, j)
    hit = roster._ranked.get(key)
    if hit is not None:
        return hit
    n_ops = len({roster.operator[s] for s in roster.epochs[e] if s in roster.operator})
    got, sig, ver, full = {}, [], [], 0
    for s in roster.draw_iter("signers", seed, e):
        if full == ops and n_ops == ops:
            break
        o = roster.operator.get(s)
        if o is None:
            continue
        c = got.get(o, 0)
        if c < k:
            sig.append(s)
        elif c < k + j:
            ver.append(s)
        else:
            continue
        got[o] = c + 1
        if c + 1 == k + j:
            full += 1
    if len(got) != ops or any(c < k + j for c in got.values()):
        raise Refused(f"balanced draw: every one of {ops} operators needs {k} signer and {j} checker seats in epoch {e}")
    roster._ranked[key] = (sig, ver)
    return sig, ver

def signer_places(P, roster, head: dict) -> list:

    named = named_signer_places(P, roster, head)
    return named

def seed_distinct(P, roster, head: dict, e: int) -> list:

    seed = head_seed(P, head, roster)
    pool, where = None, ()
    if getattr(P, "tier_pools", False):
        tp = getattr(roster, "tier_pools", None)
        if tp is None:
            raise Refused("tier_pools: no tier pools attached to the roster")
        t, i, pool = tp.pool_for(P, roster, head, e, seed,
                                 lot_bound(P, roster, head) if getattr(P, "pool_by_lot", False) else None)
        where = (("pool", t, i),)
    key = ("seed-distinct", seed, e, lot_bound(P, roster, head)) + where
    hit = roster._ranked.get(key)
    if hit is None:
        reg = roster.bls[e] if e < len(roster.bls) else {}
        nodes, blss, out = set(), set(), []
        for s in roster.draw_iter("signers", seed, e, lot_before=lot_bound(P, roster, head), within=pool,
                                  inside=getattr(P, "pool_inside", False)):
            if pool is not None and s not in pool:
                continue
            k, b = node_key(roster, e, s), reg.get(s)
            if k is None or k.lower() in nodes or (b is not None and b in blss):
                continue
            nodes.add(k.lower())
            if b is not None:
                blss.add(b)
            out.append(s)
            if len(out) >= P.m + P.v:
                break
        hit = roster._ranked[key] = tuple(out)
    return list(hit)

def named_signer_places(P, roster, head: dict) -> list:

    e = check_epoch(P, roster, head)
    if P.balanced_ops:
        return list(balanced_places(P, roster, head, e)[0])
    length = P.m if P.fixes["skip_cap"] else len(roster.epochs[e])
    if len(roster.epochs[e]) < P.m + P.v:
        raise Refused(f"roster of epoch {e} too small for {P.m} signer and {P.v} verifier places")
    if getattr(P, "seed_table", False) and getattr(P, "distinct_nodes", False):
        ranked = seed_distinct(P, roster, head, e)[:length]
    else:
        ranked = roster.draw("signers", head_seed(P, head, roster), e, length, lot_before=lot_bound(P, roster, head))
    if len(ranked) < min(length, P.m):
        raise Refused(f"too few seats with a number drawn before the account's beacon for {P.m} signer places")
    return ranked

def verifier_places(P, roster, head: dict) -> list:

    named = named_verifier_places(P, roster, head)
    return named

UNSERVED = "~unserved"

def node_key(roster, e: int, seat) -> "str | None":

    try:
        return roster.epochs[e].get(seat) if isinstance(seat, str) and 0 <= e < len(roster.epochs) else None
    except (TypeError, IndexError):
        return None

def node_count(roster, e: int, seats) -> int:

    return len({k for k in (node_key(roster, e, x) for x in seats) if k is not None})

SERVED_MEMO = {"0": False, "check": "check"}.get(os.environ.get("ECASH2_SERVED_MEMO", "1"), True)

def named_verifier_places(P, roster, head: dict) -> list:

    e = check_epoch(P, roster, head)
    if P.balanced_ops:
        return list(balanced_places(P, roster, head, e)[1])
    if getattr(P, "seed_table", False) and getattr(P, "distinct_nodes", False):
        ranked = seed_distinct(P, roster, head, e)[:P.m + P.v]
    else:
        ranked = roster.draw("signers", head_seed(P, head, roster), e, P.m + P.v, lot_before=lot_bound(P, roster, head))
    if len(ranked) < P.m + P.v:
        raise Refused(f"too few seats with a number drawn before the account's beacon for {P.m} + {P.v} places")
    ver = ranked[P.m:P.m + P.v]
    if len(ver) < P.v:
        raise Refused(f"roster of epoch {e} too small for {P.v} verifier places")
    return ver

def wire_epoch_ok(roster, wire: dict, recorded=False) -> bool:

    e = wire.get("epoch")
    if not (type(e) is int and 0 <= e <= roster.current()):
        return False
    hz = getattr(roster, "wire_horizon", None)
    return recorded or hz is None or roster.age(e, roster.current(), getattr(roster, "windows_in_time", False)) <= hz

def wire_verifier_places(P, roster, wire: dict, recorded=False) -> list:
    if not wire_epoch_ok(roster, wire, recorded):
        raise Refused("wire names an epoch that does not exist or lies outside the unbonding period")

    lot = wire["epoch"] if getattr(P, "seat_lot", False) else None
    seed = H("wire", wire["rail"], wire["ext_id"])
    if getattr(P, "epoch_rand", False):
        seed = H("wire", wire["rail"], wire["ext_id"], roster.rand(wire["epoch"]))
    ranked = roster.draw("wire-verifiers", seed, wire["epoch"], P.v, lot_before=lot)
    if lot is not None and len(ranked) < P.v:
        raise Refused(f"too few seats with a number drawn by the wire's epoch for {P.v} wire checker places")
    return ranked

def head_digest(h: dict) -> bytes:
    return H("head", canon(h))

def _int(x) -> bool:
    return type(x) is int

HEAD_TYPES = {"account": str, "index": int, "balance": int, "fee_credit": int, "epoch": int, "beacon": str}
HIDDEN_HEAD_TYPES = {"account": str, "index": int, "balance_c": str, "fee_credit_c": str, "epoch": int, "beacon": str}

ROUND_HEAD_TYPES = dict(HEAD_TYPES, round=int)
ROUND_HIDDEN_HEAD_TYPES = dict(HIDDEN_HEAD_TYPES, round=int)

def head_types(h) -> dict:

    hidden_kind = isinstance(h, dict) and "balance_c" in h
    if isinstance(h, dict) and "round" in h:
        return ROUND_HIDDEN_HEAD_TYPES if hidden_kind else ROUND_HEAD_TYPES
    return HIDDEN_HEAD_TYPES if hidden_kind else HEAD_TYPES

def seed_round_shape(P, body) -> "str | None":

    old, new = body.get("old_head"), body.get("new_head")
    if not (isinstance(old, dict) and isinstance(new, dict)):
        return None
    if not getattr(P, "seed_table", False):
        if "round" in old or "round" in new:
            return "a field the rules do not read (a slot round with seed_table off)"
        return None
    if getattr(P, "chain_seed", False):
        if "round" in new or (not old.get("genesis") and "round" in old):
            return "a field the rules do not read (a slot round with chain_seed on)"
        return None
    if type(new.get("round")) is not int or new["round"] < 0:
        return "seed_table: the new head records no round of its purchase"
    if not old.get("genesis") and (type(old.get("round")) is not int or new["round"] <= old["round"]):
        return "seed_table: the new head's round is not after its old head's"
    return None

def seed_round_current(P, roster, req) -> None:

    if not getattr(P, "seed_table", False) or getattr(P, "chain_seed", False):
        return
    r, now = req.body["new_head"].get("round"), roster.slot_round()
    if r == now:
        return
    if type(r) is int and r < now and len(valid_signers(P, roster, req)) >= max(1, 2 * P.n - P.m):
        bound = getattr(P, "seed_stale_bound", -1)
        if bound < 0 or now - r <= bound:
            return
        raise Refused(f"seed_table: the body names round {r}, more than {bound} rounds before the current one")
    raise Refused("seed_table: the new slot must be bought in the beacon's current round")

def seed_content(body: dict) -> bytes:

    b = json.loads(canon(body))
    if isinstance(b.get("new_head"), dict):
        b["new_head"].pop("round", None)
    return H("seed-content", canon(b))

def seed_same_content(a, b) -> bool:

    try:
        return seed_content(a.body) == seed_content(b.body)
    except Exception:
        return False

def seed_resign_ok(P, roster, prior_blob, body: dict) -> bool:

    if not (getattr(P, "seed_resign", False) and getattr(P, "seed_table", False)):
        return False
    try:
        prior = deser(prior_blob)
        pb = prior.body
        r0, r1 = pb["new_head"].get("round"), body["new_head"].get("round")
        return type(r0) is int and type(r1) is int and r0 < r1 == roster.slot_round() and \
            same_head(P, pb["old_head"], body["old_head"]) and seed_content(pb) == seed_content(body)
    except Exception:
        return False

def _commit_hex(x) -> bool:
    if type(x) is not str or len(x) != 96:
        return False
    try:
        bytes.fromhex(x)
        return True
    except ValueError:
        return False

def head_shape_ok(h) -> bool:

    if not isinstance(h, dict):
        return False
    types = head_types(h)
    keys = set(types) | ({"genesis"} if "genesis" in h else set())
    if set(h) != keys or ("genesis" in h and h["genesis"] is not True):
        return False
    if not all(type(h[k]) is t for k, t in types.items()):
        return False
    if (types is HIDDEN_HEAD_TYPES or types is ROUND_HIDDEN_HEAD_TYPES) and not (_commit_hex(h["balance_c"]) and _commit_hex(h["fee_credit_c"])):
        return False
    return h["index"] >= 0 and h["epoch"] >= 0

def body_shape_ok(body) -> bool:
    if not (head_shape_ok(body.get("old_head")) and head_shape_ok(body.get("new_head")) and _int(body.get("fee"))
            and _int(body.get("epoch"))):
        return False
    if is_hidden(body):
        return hidden_shape_ok(body)
    outs, folds = body.get("outputs"), body.get("folds")
    return isinstance(outs, list) and all(isinstance(o, dict) and set(o) == {"payee", "amount"} and
                                          type(o["payee"]) is str and _int(o["amount"]) for o in outs) and \
        isinstance(folds, list) and all(isinstance(d, dict) and type(d.get("nul")) is str and _int(d.get("amount")) and
                                        (set(d) == {"kind", "nul", "amount"} and d["kind"] in ("wire", "credit") or

                                         set(d) == {"kind", "nul", "amount", "r"} and d["kind"] == "credit" and
                                         type(d["r"]) is str) for d in folds)

OPEN_BODY_FIELDS = {"old_head", "new_head", "outputs", "folds", "fee", "epoch", "roster", "places"}

def _pq_hfield(P, body) -> set:

    return {"pq"} if getattr(P, "pq_hidden_form", False) and "pq" in body else set()

def _pq_field(P, body) -> set:

    return {"pq"} if getattr(P, "pq_step_proof", False) and "pq" in body else set()

def is_hidden(body) -> bool:

    return isinstance(body, dict) and "zk" in body

def hidden_shape_ok(body) -> bool:

    hid = (HIDDEN_HEAD_TYPES, ROUND_HIDDEN_HEAD_TYPES)
    if not (head_types(body["old_head"]) in hid and head_types(body["new_head"]) in hid
            and isinstance(body.get("zk"), dict) and type(body.get("profile")) is str):
        return False
    outs, folds = body.get("outputs"), body.get("folds")
    return isinstance(outs, list) and all(isinstance(o, dict) and set(o) == {"tag", "c", "sealed"} and
                                          type(o["tag"]) is str and _commit_hex(o["c"]) and
                                          type(o["sealed"]) is str for o in outs) and \
        isinstance(folds, list) and all(isinstance(d, dict) and type(d.get("nul")) is str and (
            (d.get("kind") == "credit" and set(d) == {"kind", "nul", "c"} and _commit_hex(d["c"])) or

            (d.get("kind") in ("wire", "credit") and set(d) == {"kind", "nul", "amount"} and _int(d["amount"])))
        for d in folds)

INT_LIMIT = 2 ** 63

def ints_bounded(body) -> bool:

    nums = [body["fee"], body["epoch"]] + ([body["due"]] if _int(body.get("due")) else [])
    for h in (body["old_head"], body["new_head"]):
        nums += [h[k] for k, t in head_types(h).items() if t is int]
    nums += [o["amount"] for o in body["outputs"] if "amount" in o] + [d["amount"] for d in body["folds"] if "amount" in d]
    return all(0 <= x < INT_LIMIT for x in nums)

def out_index_ok(cert, i) -> bool:
    return _int(i) and 0 <= i < len(cert.body["outputs"])

CURRENCIES = ("USD", "EUR", "BTC")

USD_RATE = (1, 1)
LAB_RATES = {"USD": USD_RATE, "EUR": (27, 25), "BTC": (900, 1)}

def units_up(usd: int, rate) -> int:

    return -(-usd * rate[1] // rate[0])

def hidden_toll_min(P, rate) -> int:

    return units_up(P.min_fee, rate) if getattr(P, "seed_table", False) else 0

def toll_field(P) -> set:

    if not (getattr(P, "hidden_toll", False) and P.hidden_amounts and
            (not P.compact_proofs or getattr(P, "hidden_toll_compact", False))):
        return set()
    return {"fee_c", "toll_deal"} if getattr(P, "hidden_toll_agg", False) else {"fee_c"}

def toll_agg(P) -> bool:

    return bool(getattr(P, "hidden_toll_agg", False)) and bool(toll_field(P))

def toll_share(P, account) -> int:

    k = getattr(P, "toll_committees", 1)
    if k <= 1:
        return 0
    return int.from_bytes(H("toll-share", str(account))[:8], "big") % k

def toll_committee(P, roster, e: int, share: int = 0) -> list:

    k = getattr(P, "toll_committees", 1)
    if type(share) is not int or not 0 <= share < max(1, k):
        raise Refused(f"no toll committee {share!r}")
    n = P.toll_committee[0]
    if k <= 1:
        return _toll_draw(P, roster, e, n)
    whole = _toll_draw(P, roster, e, None)
    if len(whole) <= n:
        return list(whole)
    return [whole[(share * n + i) % len(whole)] for i in range(n)]

def _toll_draw(P, roster, e: int, cap) -> list:

    parent = max(0, min(e, len(roster.epochs)) - 1)
    keys = getattr(roster, "toll_keys", {})

    seats = roster.epochs[parent]
    bls = getattr(roster, "bls", [])
    stamp = (e, parent, cap, id(seats), len(seats), sum(1 for x in seats if x in keys),
             id(bls[parent]) if parent < len(bls) else None, len(bls[parent]) if parent < len(bls) else -1)
    kept = roster.__dict__.setdefault("_toll_committees", {})
    hit = kept.get(stamp)
    if hit is not None:
        return list(hit)
    seed = H("toll-committee", roster.digest(parent), e)
    out, nodes = [], set()
    for s in sorted((x for x in roster.epochs[parent] if x in keys), key=lambda x: H("toll-seat", seed, x)):
        k = node_key(roster, parent, s)
        if k in nodes:
            continue
        nodes.add(k)
        out.append(s)
        if len(out) == cap:
            break
    if len(kept) > 1_000:
        kept.clear()
    kept[stamp] = tuple(out)
    return out

def toll_deal_shape(P, roster, e: int, share: int = 0):

    if not toll_agg(P):
        return None
    n = len(toll_committee(P, roster, e, share))
    return (n, min(P.toll_committee[1], n))

def body_deal_shape(P, roster, body):

    try:
        e = body["new_head"]["epoch"]
        if roster is None or type(e) is not int or not 0 <= e < max(1, len(roster.epochs)):
            return None
        return toll_deal_shape(P, roster, e, toll_share(P, body["new_head"]["account"]))
    except (KeyError, TypeError):
        return None

def toll_rule(P, rate):

    if not toll_field(P):
        return None
    num, den = P.hidden_toll_rate
    return (fee_for(P, [], rate), num, den, P.hidden_toll_bits)

def hidden_bits(P):

    fc = getattr(P, "fc_bits", None)
    return P.bal_bits if fc is None or fc == P.bal_bits else (P.bal_bits, fc)

def table_cap_units(P, rate) -> int:

    cap = getattr(P, "table_cap", 0)
    return units_down(cap, rate) if cap else 0

def units_down(usd: int, rate) -> int:

    return usd * rate[1] // rate[0]

def usd_up(units: int, rate) -> int:

    return -(-units * rate[0] // rate[1])

def rate_at(P, roster, cur: str, epoch) -> tuple | None:

    if roster is None or not P.fixes["limits_in_dollars"] or cur == "USD":
        return USD_RATE
    t = roster.epoch_rates
    return t[epoch if _int(epoch) and 0 <= epoch < len(t) else -1].get(cur)

def body_rate(P, roster, body) -> tuple:

    r = rate_at(P, roster, head_currency(roster, body["old_head"]) if roster is not None else "USD",
                body["new_head"]["epoch"])
    if r is None:
        raise Refused("no posted rate for this account's currency")
    return r

def wire_currency(w: dict) -> str:
    return w.get("cur", "USD")

def head_currency(roster, head: dict) -> str:
    return roster.beacon_cur.get(head.get("beacon"), "USD") if isinstance(head, dict) else "USD"

def genesis_head(account: str, epoch: int, beacon: str, hidden_amounts: bool = False) -> dict:
    if hidden_amounts:
        return {"account": account, "index": 0, "balance_c": hidden.ZERO_C, "fee_credit_c": hidden.ZERO_C,
                "epoch": epoch, "beacon": beacon, "genesis": True}
    return {"account": account, "index": 0, "balance": 0, "fee_credit": 0, "epoch": epoch, "beacon": beacon,
            "genesis": True}

def genesis_ok(roster, old: dict, P=None) -> bool:
    if not (head_shape_ok(old) and old == genesis_head(old["account"], old["epoch"], old["beacon"],
                                                       head_types(old) is HIDDEN_HEAD_TYPES) and
            roster.beacons.get(old["beacon"]) == old["account"]):
        return False
    if P is not None and P.fixes["genesis_pinned"]:
        info = roster.beacon_info.get(old["beacon"])
        return info is not None and info[0] == old["epoch"]
    return True

def opening_folds_beacon_wire(P, roster, body) -> bool:

    if not (P.fixes["genesis_pinned"] and body["old_head"].get("genesis")):
        return True
    info = roster.beacon_info.get(body["old_head"]["beacon"])
    return info is not None and any(d.get("nul") == info[1] for d in body["folds"])

def body_digest(body: dict) -> bytes:
    return H("body", canon(body))

_DEAL_CANON: dict = {}

def _canon_with_deal(body: dict) -> "bytes | None":

    d = body["toll_deal"]
    if type(d) is not dict or d.keys() != {"C", "E", "enc"} or type(d["E"]) is not str or \
            type(d["C"]) is not list or type(d["enc"]) is not list or \
            any(type(x) is not str for x in d["C"]) or any(type(x) is not str for x in d["enc"]):
        return None
    if any(type(k) is not str for k in body):
        return None
    key = (d["E"], tuple(d["C"]), tuple(d["enc"]))
    db = _DEAL_CANON.get(key)
    if db is None:
        db = canon(d)
        if len(_DEAL_CANON) > 4_096:
            _DEAL_CANON.clear()
        _DEAL_CANON[key] = db
    return b"{" + b",".join(canon(k) + b":" + (db if k == "toll_deal" else canon(body[k])) for k in sorted(body)) + b"}"

def body_form(P, body):

    return is_hidden(body) if getattr(P, "hidden_tiers", False) else None

def fee_for(P, outputs, rate=USD_RATE, form=None) -> int:

    if not P.fixes["admission"]:
        return 0
    if P.hidden_amounts if form is None else form:
        return max(units_up(hidden.PROFILES[P.profile].toll, rate), hidden_toll_min(P, rate))
    moved = sum(o["amount"] for o in outputs)
    return max(units_up(P.min_fee, rate), int(moved * P.fee_rate_bp / 10_000))

class Proof:

    @staticmethod
    def check(P, body: dict, credit_values: list, roster=None, verify=None, sample=None) -> str | None:

        if (is_hidden(body) or (isinstance(body.get("old_head"), dict) and "balance_c" in body["old_head"])
                if getattr(P, "hidden_tiers", False) and isinstance(body, dict)
                else P.hidden_amounts or is_hidden(body)):
            return Proof.check_hidden(P, body, credit_values, roster, verify, sample)
        if P.fixes["canonical_types"] and not body_shape_ok(body):
            return "not in canonical form (exact integers and strings only)"
        if P.fixes["int_bounds"] and body_shape_ok(body) and not ints_bounded(body):
            return "an integer field outside [0, 2**63)"
        if P.fixes["open_exact"] and (set(body) - ({"due"} if P.third_band else set()) - _pq_field(P, body) != OPEN_BODY_FIELDS or
                                      any(len(o["payee"]) > 64 for o in body["outputs"])):
            return "a field the rules do not read, or a payee longer than an account name"
        why = seed_round_shape(P, body)
        if why:
            return why
        old, new = body["old_head"], body["new_head"]
        nums = [old["balance"], old["fee_credit"], new["balance"], new["fee_credit"], body["fee"]]
        nums += [o["amount"] for o in body["outputs"]] + list(credit_values)
        if any(not isinstance(x, int) or x < 0 for x in nums):
            return "a negative or non-integer amount"
        if P.fixes["positive_outputs"] and any(o["amount"] <= 0 for o in body["outputs"]):
            return "an output of no value"
        try:
            rate = body_rate(P, roster, body)
        except Refused as e:
            return e.why
        why = third_band_shape(P, body, rate)
        if why:
            return why
        cap = units_down(P.third_band_top if P.third_band else P.payment_cap, rate)
        if any(o["amount"] > cap for o in body["outputs"]):
            return "over the per-payment cap"
        if P.fixes["total_cap"] and sum(o["amount"] for o in body["outputs"]) > cap:
            return "the payment's total is over the per-payment cap"
        if getattr(P, "table_cap", 0) and sum(o["amount"] for o in body["outputs"]) > units_down(P.table_cap, rate):
            return "the payment's total is over the table cap"
        if P.fixes["epoch_current"] and new["epoch"] < old["epoch"]:
            return "the new head's epoch is before its old head's"
        if new["index"] != old["index"] + 1 or new["account"] != old["account"] or new.get("genesis") or \
                new.get("beacon") != old.get("beacon"):
            return "the new head does not follow the old head"
        if P.fixes["admission"] and new["index"] > slot_cap(P):
            return "chain cap reached"
        if body["fee"] < fee_for(P, body["outputs"], rate, body_form(P, body)):
            return "fee too low"
        opening = bool(old.get("genesis"))
        if P.fixes["admission"] and opening and new["fee_credit"] < units_up(P.open_fee, rate):
            return "opening fee not paid"
        if new["fee_credit"] > old["fee_credit"] and not opening:
            return "the fee credit grows only at opening"
        if len(body["folds"]) != len(credit_values):
            return "fold list does not match"
        if P.fixes["fee_credit_locked"] and not opening:
            used = old["fee_credit"] - new["fee_credit"]
            if used > body["fee"]:
                return "prepaid fee credit turned into spendable balance"
        ins = old["balance"] + old["fee_credit"] + sum(credit_values)
        outs = sum(o["amount"] for o in body["outputs"]) + new["balance"] + new["fee_credit"] + body["fee"]
        if ins != outs:
            return f"does not add up ({ins} in, {outs} out)"
        return None

    @staticmethod
    def shape_only(P, body: dict, roster=None) -> str | None:

        if not is_hidden(body):

            if P.fixes["canonical_types"] and not body_shape_ok(body):
                return "not in canonical form (exact integers and strings only)"
            if P.fixes["int_bounds"] and body_shape_ok(body) and not ints_bounded(body):
                return "an integer field outside [0, 2**63)"
            if P.fixes["open_exact"] and (set(body) - ({"due"} if P.third_band else set()) - _pq_field(P, body)
                                          != OPEN_BODY_FIELDS or any(len(o["payee"]) > 64 for o in body["outputs"])):
                return "a field the rules do not read, or a payee longer than an account name"
            return None
        shape = body_shape_ok(body)
        if not shape:
            return "not in canonical form (hidden payment)"
        if not ints_bounded(body):
            return "an integer field outside [0, 2**63)"
        if body["profile"] != P.profile and not (P.third_band and body["profile"] == "large"):
            return "not this network's toll profile"
        if not P.fixes["zk_exact"]:
            return None
        try:
            rate = body_rate(P, roster, body)
        except Refused as e:
            return e.why
        extra = set(body) - {"zk", "old_head", "new_head", "fee", "profile", "outputs", "folds", "band", "epoch",
                             "roster", "places"} - ({"due"} if P.third_band else set()) - toll_field(P) - _pq_hfield(P, body)
        return "a field the rules do not read" if extra else hidden.exact_why(body, body["zk"], rate, P.compact_proofs,
                                                                               hidden_bits(P), table_cap_units(P, rate), toll_rule(P, rate))

    @staticmethod
    def check_hidden(P, body: dict, credit_values: list, roster=None, verify=None, sample=None) -> str | None:

        if not P.hidden_amounts:
            return "a hidden payment where amounts are open"
        if not isinstance(body, dict) or not is_hidden(body):
            return "not in canonical form (hidden payment)"
        shape = body_shape_ok(body)

        if P.fixes["canonical_types"] and not shape:
            return "not in canonical form (hidden payment)"
        if shape and not ints_bounded(body):
            return "an integer field outside [0, 2**63)"
        if body["profile"] != P.profile and not (P.third_band and body["profile"] == "large"):
            return "not this network's toll profile"
        why = third_band_shape(P, body)
        if why:
            return why
        why = seed_round_shape(P, body)
        if why:
            return why
        old, new = body["old_head"], body["new_head"]
        if P.fixes["epoch_current"] and new["epoch"] < old["epoch"]:
            return "the new head's epoch is before its old head's"
        if new["index"] != old["index"] + 1 or new["account"] != old["account"] or new.get("genesis") or \
                new.get("beacon") != old.get("beacon"):
            return "the new head does not follow the old head"
        if P.fixes["admission"] and new["index"] > slot_cap(P):
            return "chain cap reached"
        try:
            rate = body_rate(P, roster, body)
        except Refused as e:
            return e.why
        if P.fixes["admission"] and not toll_field(P) and \
                body["fee"] < fee_for(P, body["outputs"], rate, body_form(P, body)):
            return "fee too low"
        if len(body["folds"]) != len(credit_values):
            return "fold list does not match"
        for d, v in zip(body["folds"], credit_values):
            if v != (d["c"] if "c" in d else d["amount"]):
                return "fold list does not match"
        if P.pq_seal and P.fixes["seal_kem_only"] and shape and new["epoch"] >= P.pq_seal_from and \
                any(len(o["sealed"]) != hidden.SEALED_KEM for o in body["outputs"]):
            return "an output without the quantum-safe seal this network requires"
        exact = P.fixes["zk_exact"] and shape
        if exact:
            extra = set(body) - {"zk", "old_head", "new_head", "fee", "profile", "outputs", "folds", "band", "epoch",
                                 "roster", "places"} - ({"due"} if P.third_band else set()) - toll_field(P) - _pq_hfield(P, body)
            why = "a field the rules do not read" if extra else hidden.exact_why(body, body["zk"], rate, P.compact_proofs,
                                                                                         hidden_bits(P), table_cap_units(P, rate), toll_rule(P, rate))
            if why:
                return why
        return hidden.check({k: x for k, x in body.items() if k != "zk"}, body["zk"], not P.fixes["admission"],
                            not P.fixes["fee_credit_locked"], not P.fixes["verifier_recheck_folds"],
                            not P.fixes["total_cap"], not P.fixes["positive_outputs"], rate, P.compact_proofs, verify,
                            hidden_bits(P), bool(getattr(P, "seed_table", False)), table_cap_units(P, rate),
                            hidden_toll_min(P, rate), sample,
                            bool(getattr(P, "hidden_tiers", False)), toll_rule(P, rate),
                            toll_deal=body_deal_shape(P, roster, body)) or \
            (hidden.exact_end(body["zk"], not P.fixes["total_cap"], not P.fixes["positive_outputs"],
                              not P.fixes["fee_credit_locked"]) if exact else None)

@dataclass
class Certificate:
    body: dict
    sigs: dict
    skips: list
    prev: "Certificate | None" = None
    folds: list | None = None
    accept: dict | None = None
    owner: dict | None = None
    releases: list | None = None

    def digest(self) -> bytes:
        return body_digest(self.body)

    def spent_head(self) -> dict:
        return self.body["old_head"]

    def light(self) -> "Certificate":

        return Certificate(self.body, self.sigs, self.skips, None, None, self.accept, self.owner, self.releases)

def rotate_msg(seat: str, epoch: int, new_vk: bytes, new_bpk: bytes | None = None) -> bytes:

    if new_bpk is None:
        return H("rotate", seat, epoch, new_vk)
    return H("rotate", seat, epoch, new_vk, new_bpk)

def sig_msg(bd: bytes, seat: str, serial: int) -> bytes:
    return H("sign", bd, seat, serial)

TOT_BYTES = 12

def sig_msg_t(bd: bytes, seat: str, serial: int, total: int, epoch: int) -> bytes:
    return H("sign+total", bd, seat, serial, total, epoch)

EPOCH_BYTES = 4

_AT_EPOCH = hashlib.sha512(len(b"at-epoch").to_bytes(4, "big") + b"at-epoch")

def at_epoch(msg: bytes, es: int) -> bytes:

    if type(msg) is not bytes or type(es) is not int:
        return H("at-epoch", msg, es)
    h, e = _AT_EPOCH.copy(), str(es).encode()
    h.update(len(msg).to_bytes(4, "big") + msg + len(e).to_bytes(4, "big") + e)
    return h.digest()[:32]

def epoch_window(P, roster, body):

    try:
        ne, now = body["new_head"]["epoch"], roster.current()
    except (KeyError, TypeError, IndexError):
        return None
    if not _int(ne):
        return None
    hard = tuple(sorted(h for h in list(getattr(roster, "hard_epochs", ())) if ne < h <= now))
    return ne, now, hard

def in_window(P, win, es) -> bool:

    if win is None or es is None:
        return False
    ne, now, hard = win
    if not ne <= es <= now:
        return False
    d = es - ne
    return d <= P.epoch_grace or d <= P.epoch_grace + sum(1 for h in hard if h <= es)

def split_sig(sig: bytes):

    if len(sig) in (64 + TOT_BYTES, 64 + TOT_BYTES + EPOCH_BYTES):
        return sig[:64], int.from_bytes(sig[64:72], "big"), int.from_bytes(sig[72:76], "big")
    return (sig[:64] if len(sig) == 64 + EPOCH_BYTES else sig), None, None

def sig_epoch(sig) -> int | None:

    sig = sig if isinstance(sig, bytes) else bytes.fromhex(sig)
    if len(sig) in (64 + EPOCH_BYTES, 64 + TOT_BYTES + EPOCH_BYTES):
        return int.from_bytes(sig[-EPOCH_BYTES:], "big")
    return None

def sig_epoch_ok(P, roster, body: dict, sig) -> bool:

    try:
        es = sig_epoch(sig)
    except (ValueError, TypeError):
        return False
    return in_window(P, epoch_window(P, roster, body), es)

def seat_signed(bd: bytes, seat: str, serial: int, sig) -> tuple:

    sig = sig if isinstance(sig, bytes) else bytes.fromhex(sig)
    if len(sig) == 64:
        return sig_msg(bd, seat, serial), sig
    if len(sig) == 64 + TOT_BYTES:
        s, t, e = split_sig(sig)
        return sig_msg_t(bd, seat, serial, t, e), s
    if len(sig) == 64 + EPOCH_BYTES:
        return at_epoch(sig_msg(bd, seat, serial), int.from_bytes(sig[64:], "big")), sig[:64]
    if len(sig) == 64 + TOT_BYTES + EPOCH_BYTES:
        s, t, e = split_sig(sig)
        return at_epoch(sig_msg_t(bd, seat, serial, t, e), sig_epoch(sig)), s
    raise ValueError("signature length")

def skip_ask_msg(head: dict, asked: str, asker: str, ke=None) -> bytes:

    if ke is None:
        return H("skip-ask", canon(head), asked, asker)
    return H("skip-ask", canon(head), asked, asker, "ke", ke)

def rep_skip_ask_msg(head: dict, asked: str, asker: str, node: str, e: int) -> bytes:

    return H("skip-ask-rep", canon(head), asked, asker, node, e)

def seat_verify(vk, bd: bytes, seat: str, serial: int, sig) -> None:

    vk.verify(*seat_signed(bd, seat, serial, sig))

_queue = threading.local()

def own_queue(f):

    @functools.wraps(f)
    def run(self, *a, **k):
        return _run(self, *a, **k)

    def _run(self, *a, **k):
        before = getattr(_queue, "judge", sigbatch.judge)
        _queue.judge = self.sigs.verify if self.sigs else sigbatch.judge
        try:
            return f(self, *a, **k)
        finally:
            _queue.judge = before
    return run

def own_coin(f):

    return f

class Checks:

    def __init__(self):
        self.names, self.items = [], []

    def add(self, name, vk, msg: bytes, sig: bytes):
        if isinstance(vk, sigbatch.Key):
            self.items.append((name, (vk.encode(), msg, sig)))
        else:
            vk.verify(msg, sig)
            self.names.append(name)

    def valid(self) -> list:
        if self.items:
            good = getattr(_queue, "judge", sigbatch.judge)([i for _, i in self.items])
            self.names += [n for (n, _), g in zip(self.items, good) if g]
            self.items = []
        return self.names

def ring_places(P, roster, head: dict) -> list:

    if not getattr(P, "ring_wire_jury", False):
        return signer_places(P, roster, head)
    e = check_epoch(P, roster, head)
    key = ("ring-wire-jury", head["account"], head["index"], head.get("beacon"), e)
    hit = roster.__dict__.setdefault("_ring_juries", {}).get(key)
    if hit is None:
        seed = H("wire-canon", head["account"], head["index"], head["beacon"])
        hit = roster.draw("wire-canon", seed, e, P.wire_jury)
        if len(hit) < P.wire_jury:
            raise Refused(f"roster of epoch {e} too small for a wire jury of {P.wire_jury}")
        roster._ring_juries[key] = hit
    return list(hit)

def ring_need(P) -> int:

    if not getattr(P, "ring_wire_jury", False):
        return P.n
    return 2 * P.wire_jury // 3 + 1

def ring_slot_digest(P, roster, head: dict, dg: bytes, places=None) -> bytes:
    places = ring_places(P, roster, head) if places is None else places
    e = check_epoch(P, roster, head)
    return H("ring-slot", dg, head["account"], head["index"], roster.digest(e), H("places", canon(places)))

def ring_prev_ok(P, roster, old: dict, prev) -> str | None:

    if not P.fixes.get("ring_prev", False):
        return None
    try:
        if old.get("genesis"):
            return "R5: a ring body cannot spend an opening"
        if not isinstance(prev, Certificate) or not same_head(P, prev.body["new_head"], old):
            return "R5: the ring body's old head is not the new head of a certificate shown"
        why = sigs_ok(P, roster, prev)
        if why:
            return "R5: predecessor certificate: " + why
        why = acceptance_ok(P, roster, prev)
        if why:
            return "R5: predecessor not accepted by its verifiers: " + why
    except Refused as x:
        return "R5: " + x.why
    except (KeyError, TypeError, ValueError, IndexError, AttributeError) as x:
        return f"R5: malformed predecessor ({type(x).__name__})"
    return None

def ring_key_epoch(P, roster, bodies: list) -> str | None:

    if not getattr(roster, "key_rotation", False):
        return None
    try:
        kes = {key_epoch(P, roster, b) for b in bodies}
    except Refused as x:
        return x.why
    if len(kes) != 1:
        return "a ring's bodies must name one key epoch (one ring, one key epoch)"
    return None

def lapse_key_epoch(P, roster, pw: dict, head: dict):

    if not getattr(roster, "key_rotation", False):
        return None
    e = pw.get("epoch")
    if type(e) is not int or not 0 <= e <= roster.current():
        raise Refused("the wire names a key epoch that does not exist")
    return e

def lapse_cert_ok(P, roster, pw: dict, head: dict, sigs: dict) -> str | None:

    try:
        if not getattr(P, "ring_settle", False):
            return "ring settlement is off"
        if not isinstance(head, dict) or head.get("account") != pw["account"] or head.get("index") != pw["index"]:
            return "the lapse must name the wire's head"
        why = ringmod.wire_key_ok(P, pw, -1)
        if why:
            return why
        if not isinstance(sigs, dict):
            return "malformed lapse certificate"
        ke = lapse_key_epoch(P, roster, pw, head)
        e = check_epoch(P, roster, head) if ke is None else ke
        places = ring_places(P, roster, head)
        dg = ringmod.lapse_digest(ringmod.wire_fields(pw))
        sd, checks = ring_slot_digest(P, roster, head, dg, places), Checks()
        for seat, x in sigs.items():
            if seat not in places:
                continue
            vk = roster.key(e, seat)
            try:
                if vk is None or not isinstance(x, dict) or not _int(x.get("serial")) or not isinstance(x.get("sig"), str):
                    continue
                checks.add(seat, vk, *seat_signed(sd, seat, x["serial"], bytes.fromhex(x["sig"])))
            except (BadSignatureError, ValueError, TypeError):
                pass
        good = len(set(checks.valid()))
        if good < ring_need(P) and getattr(P, "strike", False) and getattr(P, "strike_lapse", False):
            from . import strike as _st
            good += len(_st.ring_replaced(P, roster, head, dg, sd, places, sigs))
        if good < ring_need(P):
            return f"the lapse: only {good} valid signatures of {ring_need(P)}"
    except Refused as x:
        return x.why
    except (KeyError, TypeError, ValueError, IndexError, AttributeError) as x:
        return f"malformed lapse certificate ({type(x).__name__})"
    return None

def ring_cert_ok(P, roster, ring: dict, bodies: list, sigs: list, prevs: list | None = None) -> str | None:

    try:
        if not isinstance(sigs, list) or len(sigs) != len(bodies):
            return "one signature set for each wire of the ring"
        if P.fixes.get("ring_prev", False):
            if not isinstance(prevs, list) or len(prevs) != len(bodies):
                return "R5: one predecessor certificate for each ring body"
            for i, b in enumerate(bodies):
                why = ring_prev_ok(P, roster, b["old_head"], prevs[i])
                if why:
                    return f"wire {i} of the ring: {why}"
        why = ring_key_epoch(P, roster, bodies)
        if why:
            return why
        dg = ringmod.ring_digest(ring, bodies)
        for i, b in enumerate(bodies):
            old = b["old_head"]
            places = ring_places(P, roster, old)

            sd, e, checks = ring_slot_digest(P, roster, old, dg, places), key_epoch(P, roster, b), Checks()
            for seat, x in (sigs[i] or {}).items():
                if seat not in places:
                    continue
                vk = roster.key(e, seat)
                try:
                    if vk is None or not isinstance(x, dict) or not _int(x.get("serial")) or \
                            not isinstance(x.get("sig"), str):
                        continue
                    checks.add(seat, vk, *seat_signed(sd, seat, x["serial"], bytes.fromhex(x["sig"])))
                except (BadSignatureError, ValueError, TypeError):
                    pass
            good = len(set(checks.valid()))
            if good < ring_need(P) and getattr(P, "strike", False):
                from . import strike as _st
                good += len(_st.ring_replaced(P, roster, old, dg, sd, places, sigs[i] or {}))
            if good < ring_need(P):
                return f"wire {i} of the ring: only {good} valid signatures of {ring_need(P)}"
    except Refused as x:
        return x.why
    except (KeyError, TypeError, ValueError, IndexError, AttributeError) as x:
        return f"malformed ring certificate ({type(x).__name__})"
    return None

def ring_origin(P, fold) -> bool:

    return bool(getattr(P, "ring_settle", False) and getattr(P, "ring_out_fold", False)) and \
        isinstance(fold, dict) and fold.get("kind") == "credit" and fold.get("ring") is not None

def ring_origin_ok(P, roster, fold) -> str | None:

    if not ring_origin(P, fold):
        return "a ring body's output folds only with Params.ring_out_fold"
    try:
        cert, blob = fold["cert_obj"], fold["ring"]
        bd = cert.digest().hex()
        rdg, wid = getattr(roster, "ring_of_body", {}).get(bd), getattr(roster, "ring_bodies", {}).get(bd)
        if rdg is None or wid is None:
            return "not a body of a ring the consortium recorded"
        if not isinstance(blob, dict) or not isinstance(blob.get("bodies"), list):
            return "no ring certificate with the fold"
        ring, bodies = blob["ring"], blob["bodies"]
        dg = ringmod.ring_digest(ring, bodies)
        if dg.hex() != rdg:
            return "the ring shown is not the one the consortium recorded"
        idx = [i for i, b in enumerate(bodies) if body_digest(b).hex() == bd]
        if len(idx) != 1 or ringmod.wire_id(ring["wires"][idx[0]]) != wid:
            return "the body is not one wire's body of that ring"
        o = fold["out"]
        if not out_index_ok(cert, o):
            return "credit output index is not an exact integer in range"
        if ringmod.ring_nul(wid, o) in roster.ring_consumed:
            return "a ring credit is consumed with its ring and folds nowhere else"
        old = cert.body["old_head"]
        places = signer_places(P, roster, old)
        sd, e, checks = ring_slot_digest(P, roster, old, dg, places), key_epoch(P, roster, cert.body), Checks()
        sigs = cert.sigs if isinstance(cert.sigs, dict) else {}
        for seat, x in sigs.items():
            if seat not in places:
                continue
            vk = roster.key(e, seat)
            try:
                if vk is None or not isinstance(x, dict) or not _int(x.get("serial")) or not isinstance(x.get("sig"), str):
                    continue
                checks.add(seat, vk, *seat_signed(sd, seat, x["serial"], bytes.fromhex(x["sig"])))
            except (BadSignatureError, ValueError, TypeError):
                pass
        good = len(set(checks.valid()))
        if good < P.n and getattr(P, "strike", False):
            from . import strike as _st
            good += len(_st.ring_replaced(P, roster, old, dg, sd, places, sigs))
        if good < P.n:
            return f"ring certificate of the paying wire: only {good} valid signatures of {P.n}"
    except Refused as x:
        return x.why
    except (KeyError, TypeError, ValueError, IndexError, AttributeError) as x:
        return f"malformed ring origin ({type(x).__name__})"
    return None

def sigs_ok(P, roster, cert: Certificate) -> str | None:

    body, old = cert.body, cert.body["old_head"]
    if body["epoch"] != old["epoch"] or body["roster"] != roster.digest(old["epoch"]):
        return "not bound to its head's roster epoch"
    places = signer_places(P, roster, old)
    if P.fixes["epoch_binding"] and body["places"] != H("places", canon(named_signer_places(P, roster, old))).hex():
        return "not bound to its exact sequence"
    good = valid_signers(P, roster, cert, places)
    if len(good) < P.n:
        return f"only {len(good)} valid signatures of {P.n}"
    if P.vouch_k:
        k, have = vouch_need(P), len(valid_vouchers(P, roster, cert, places, good))
        if have < k:
            return f"only {have} valid vouches of {k}"
    return None

def vouch_need(P) -> int:

    return max(1, min(int(P.vouch_k), P.n))

def vouch_window(P, places: list) -> list:

    return places[:vouch_need(P) + (P.m - P.n)]

def vouch_msg(bd: bytes, seat: str) -> bytes:

    return H("vouch-k", bd, seat)

def valid_vouchers(P, roster, cert: Certificate, places=None, good=None) -> list:

    old = cert.body["old_head"]
    places = signer_places(P, roster, old) if places is None else places
    good = set(valid_signers(P, roster, cert, places) if good is None else good)
    e, bd, out = key_epoch(P, roster, cert.body), cert.digest(), []
    for seat in vouch_window(P, places):
        s = cert.sigs.get(seat)
        if seat not in good or not isinstance(s, dict) or not isinstance(s.get("vouch"), str):
            continue
        vk = roster.key(e, seat)
        try:
            vk.verify(vouch_msg(bd, seat), bytes.fromhex(s["vouch"]))
            out.append(seat)
        except Exception:
            pass
    return out

def strike_use_slot(nul, acc) -> bytes:

    nul = bytes.fromhex(nul) if isinstance(nul, str) else bytes(nul)
    return H("strike-use", nul, bytes.fromhex(acc) if isinstance(acc, str) else bytes(acc))

def strike_wire_slot(nul) -> bytes:

    nul = bytes.fromhex(nul) if isinstance(nul, str) else bytes(nul)
    return H("strike-wire", nul)

def fold_stand_ins(P, roster, slot: bytes, binding: bytes, places, held, bls_keys: bool) -> dict:

    book = getattr(roster, "strike_book", None)
    if book is None or book.paid.get(slot) != binding:
        return {}
    out = {}
    for x in book.struck_nodes.get(slot, ()):
        y, e = book.rep(slot, x), book.repe(slot, x)
        if x in places and y is not None and e is not None and y not in held and y not in roster.tombstoned:
            k = roster.bls_key(e, y) if bls_keys else roster.key(e, y)
            if k is not None:
                out[x] = (y, k)
    return out

def strike_epochs(P, roster, old: dict, bd: bytes, body: dict | None = None) -> set:

    book = getattr(roster, "strike_book", None)
    if not getattr(P, "strike", False) or book is None:
        return set()
    slot = head_digest(old)
    out = set(book.hard.get(slot, ())) if book.paid.get(slot) == bd else set()
    if body is not None:
        binding = None
        for f in body.get("folds") or ():
            if isinstance(f, dict) and f.get("kind") == "credit" and isinstance(f.get("nul"), str):
                us = strike_use_slot(f["nul"], old["account"])
                if us in book.paid:
                    binding = binding_digest(body) if binding is None else binding
                    if book.paid[us] == binding:
                        out |= set(book.hard.get(us, ()))
            elif getattr(P, "strike_wire", False) and isinstance(f, dict) and f.get("kind") == "wire" and \
                    isinstance(f.get("nul"), str):
                ws = strike_wire_slot(f["nul"])
                if ws in book.paid:
                    binding = binding_digest(body) if binding is None else binding
                    if book.paid[ws] == binding:
                        out |= set(book.hard.get(ws, ()))
    return out

def valid_signers(P, roster, cert: Certificate, places=None) -> list:

    old = cert.body["old_head"]
    places = signer_places(P, roster, old) if places is None else places
    e, bd, out = key_epoch(P, roster, cert.body), cert.digest(), []
    checks, se = Checks(), getattr(P, "sign_epoch", False)
    win = epoch_window(P, roster, cert.body) if se else None
    for seat, s in cert.sigs.items():
        if seat not in places:
            continue
        vk = roster.key(e, seat)
        try:
            if vk is None or not isinstance(s, dict) or not _int(s.get("serial")) or not isinstance(s.get("sig"), str):
                continue
            raw = bytes.fromhex(s["sig"])
            if se and not in_window(P, win, sig_epoch(raw)):
                continue
            checks.add(seat, vk, *seat_signed(bd, seat, s["serial"], raw))
        except (BadSignatureError, ValueError, TypeError):
            pass
    out += checks.valid()
    if getattr(P, "strike", False):
        from .strike import replaced_places
        out = sorted(set(out) | set(replaced_places(P, roster, cert, places)))
    return sorted(out)

def open_floor(P, body, roster=None) -> int:

    if is_hidden(body):
        return band_stake(P, body, body_rate(P, roster, body))
    return usd_up(sum(o["amount"] for o in body["outputs"]), body_rate(P, roster, body))

def band_stake(P, body, rate) -> int:

    amount = hidden.PROFILES[body["profile"]].cap
    if isinstance(body.get("band"), list) and len(body["band"]) == 2:
        amount = min(amount, usd_up(body["band"][1], rate))
    if getattr(P, "table_cap", 0):
        amount = min(amount, P.table_cap)
    return amount

def third_band_shape(P, body, rate=None) -> str | None:

    has_due = isinstance(body, dict) and "due" in body
    if not P.third_band:
        return "a field the rules do not read" if has_due else None
    if is_hidden(body):
        big = body.get("profile") == "large"
    else:
        big = sum(o["amount"] for o in body["outputs"]) > units_down(P.payment_cap, rate or USD_RATE)
    if big and not (has_due and _int(body["due"])):
        return "a third-band payment without its due time"
    if has_due and not big:
        return "a due time on a payment outside the third band"
    return None

def due_open(P, roster, body, slack: float = 0.0) -> bool:

    if not P.third_band or not isinstance(body, dict) or not _int(body.get("due")):
        return True
    return roster.clock() <= body["due"] + slack

def stake_share(P) -> float:

    return (1 + P.stake_margin) / ((2 * P.n - P.m) * (1 - tail(P.v, P.rotten_bound, 2 * P.u - P.v)))

def stated_ok(P, roster, body, t, te, stake) -> bool:

    if t is None:
        return False
    if stake_share(P) * t > stake:
        return False
    if P.fixes["totals_sound"]:
        ne = body["new_head"]["epoch"]
        return ne <= te <= ne + P.epoch_grace and t >= open_floor(P, body, roster)
    return True

def totals_check(P, roster, cert: Certificate):

    old = cert.body["old_head"]
    e, rows = check_epoch(P, roster, old), []
    stakes = roster.epoch_stake[e] if e < len(roster.epoch_stake) else roster.stake
    for seat in valid_signers(P, roster, cert):
        s = cert.sigs[seat]
        _, t, te = split_sig(bytes.fromhex(s["sig"]))
        if not stated_ok(P, roster, cert.body, t, te, stakes.get(seat, 0)):
            continue
        rows.append((seat, s["serial"], t, te))
    return (None if len(rows) >= P.n else f"only {len(rows)} signatures with a covered stated total of {P.n}"), rows

def totals_inconsistent(a, b) -> bool:

    if a[0] == b[0]:
        return tuple(a[1:3]) != tuple(b[1:3]) or (len(a) > 4 and len(b) > 4 and a[4] != b[4])
    if a[0] > b[0]:
        a, b = b, a
    if b[2] < a[2]:
        return True
    return b[2] == a[2] and b[1] < a[1] + b[3]

def total_statement(P, roster, seat, body, serial, sig):

    if P.fixes["totals_sound"] and not (type(serial) is int and type(sig) is str):
        raise ValueError("a serial is an exact integer")
    bd = body_digest(body)
    vk = roster.key(key_epoch(P, roster, body), seat)
    seat_verify(vk, bd, seat, serial, sig)
    _, t, te = split_sig(bytes.fromhex(sig))
    if t is None:
        raise ValueError("states no total")
    return (serial, t, te, open_floor(P, body, roster)) + ((bd,) if P.fixes["totals_sound"] else ()), vk.encode()

def confession_ok(P, roster, conf) -> bool:

    try:
        seat, stmts = conf
        if len(stmts) != 2:
            return False
        (a, ka), (b, kb) = [total_statement(P, roster, seat, *x) for x in stmts]
        return (ka == kb or not P.fixes["totals_sound"]) and totals_inconsistent(a, b)
    except Exception:
        return False

def digest_statement(P, roster, seat, bd_hex: str, ke: int, serial, sig):

    if not (type(serial) is int and type(sig) is str and type(ke) is int and 0 <= ke < len(roster.epochs)):
        raise ValueError("malformed row")
    bd = bytes.fromhex(bd_hex)
    vk = roster.key(ke, seat)
    seat_verify(vk, bd, seat, serial, sig)
    _, t, te = split_sig(bytes.fromhex(sig))
    if t is None:
        raise ValueError("states no total")
    return (serial, t, te, 0, bd), vk.encode()

def digest_confession_ok(P, roster, conf) -> bool:

    try:
        seat, stmts = conf
        if len(stmts) != 2:
            return False
        (a, ka), (b, kb) = [digest_statement(P, roster, seat, *x) for x in stmts]
        return ka == kb and totals_inconsistent(a, b)
    except Exception:
        return False

class TotalsRecord:

    def __init__(self, P, roster, blind=None):
        self.P, self.roster = P, roster
        self.rows: dict = {}
        self.confessions: list = []
        self.lock = threading.Lock()

        self.blind = getattr(P, "totals_blind", False) if blind is None else blind
        self.sealed: dict = {}
        self.public_confessions: list = []

    def public(self) -> dict:

        if not self.blind:
            return self.rows
        return {(seat, vk.hex() if isinstance(vk, bytes) else vk):
                {sr: (r[0], r[1], r[2], r[5].hex(), r[4]) for sr, r in rows.items()}
                for (seat, vk), rows in self.rows.items()}

    def publish(self, seat_rows: dict):
        if self.blind:
            return self._publish_blind(seat_rows)
        sound = self.P.fixes["totals_sound"]
        with self.lock:
            for seat, kept in seat_rows.items():
                for serial, row in kept.items():
                    vk = None
                    if sound:
                        try:
                            st, vk = total_statement(self.P, self.roster, seat, row[3], serial, row[4])
                        except Exception:
                            continue
                        row = st[1:4] + (row[3], row[4], st[4])
                    mine = self.rows.setdefault((seat, vk), {})
                    if serial in mine and mine[serial][:2] == row[:2] and mine[serial][5:] == row[5:]:
                        continue
                    for other_serial, other in mine.items():
                        if totals_inconsistent((serial,) + row[:3] + row[5:], (other_serial,) + other[:3] + other[5:]):
                            self.confessions.append(
                                (seat, [(row[3], serial, row[4]), (other[3], other_serial, other[4])]))
                    mine.setdefault(serial, row)

    def _publish_blind(self, seat_rows: dict):

        P, R = self.P, self.roster
        with self.lock:
            for seat, kept in seat_rows.items():
                for serial, row in kept.items():
                    try:
                        st, vk = total_statement(P, R, seat, row[3], serial, row[4])
                        ke = key_epoch(P, R, row[3])
                    except Exception:
                        continue
                    total, ep, floor, bd = st[1], st[2], st[3], st[4] if len(st) > 4 else body_digest(row[3])
                    mine = self.rows.setdefault((seat, vk), {})
                    pub = (total, ep, ke, None, row[4], bd)
                    if serial in mine and mine[serial][:3] == pub[:3] and mine[serial][5] == bd:
                        continue
                    for o_serial, o in mine.items():
                        a, b = (serial, total, ep, 0, bd), (o_serial, o[0], o[1], 0, o[5])
                        if totals_inconsistent(a, b):
                            self.public_confessions.append(
                                (seat, [(bd.hex(), ke, serial, row[4]), (o[5].hex(), o[2], o_serial, o[4])]))
                            continue
                        of, obody = self.sealed.get((seat, vk, o_serial), (0, None))
                        if obody is not None and totals_inconsistent(a[:3] + (floor, bd), b[:3] + (of, o[5])):
                            self.confessions.append((seat, [(row[3], serial, row[4]), (obody, o_serial, o[4])]))
                    if serial not in mine:
                        mine[serial] = pub
                        self.sealed[(seat, vk, serial)] = (floor, row[3])

    def caught(self) -> set:
        return {c[0] for c in self.confessions} | {c[0] for c in self.public_confessions}

def stage1_applies(P, body, roster) -> bool:

    band = body.get("band") if isinstance(body, dict) else None
    return P.stage1_floor is not None and isinstance(band, list) and len(band) == 2 and \
        _int(band[0]) and usd_up(band[0], body_rate(P, roster, body)) >= P.stage1_floor

def gfc_ok(a) -> bool:

    g = a.get("gfc") if isinstance(a, dict) else None
    return isinstance(g, dict) and _int(g.get("i")) and all(
        isinstance(g.get(k), str) and len(g[k]) == 64 and all(ch in "0123456789abcdef" for ch in g[k])
        for k in ("c", "r"))

def gf_msg(bd: bytes, seat: str) -> bytes:

    return H("gf-sign", bd, seat)

def entry_valid(P, roster, cert: Certificate, seat: str, s) -> bool:

    old = cert.body["old_head"]
    vk = roster.key(key_epoch(P, roster, cert.body), seat)
    try:
        if vk is None or not isinstance(s, dict) or not _int(s.get("serial")) or not isinstance(s.get("sig"), str):
            return False
        seat_verify(vk, cert.digest(), seat, s["serial"], bytes.fromhex(s["sig"]))
        if P.stated_totals and P.fixes["totals_sound"]:
            e = check_epoch(P, roster, old)
            _, t, te = split_sig(bytes.fromhex(s["sig"]))
            return stated_ok(P, roster, cert.body, t, te, (roster.epoch_stake[e] if e < len(roster.epoch_stake)
                                                           else roster.stake).get(seat, 0))
        return True
    except Exception:
        return False

def head_evidence_ok(P, roster, ev, req: Certificate) -> bool:

    old = req.body["old_head"]
    try:
        d, serial, sig, blob, who = ev
        if who not in signer_places(P, roster, old) or d == req.digest():
            return False
        c = deser(blob)
        if c is None or c.digest() != d or not same_head(P, c.body["old_head"], old):
            return False
        if P.fixes["skip_answer_owner"] and owner_auth_ok(P, c) is not None:
            return False
        seat_verify(roster.key(key_epoch(P, roster, c.body), who), d, who, serial, sig)
        return True
    except Exception:
        return False

def _refusal_raise(refusals):

    for e in refusals:
        if e.evidence is not None:
            raise DoubleSpendCaught(e.why, e.evidence)
    if refusals:
        r = Refused(refusals[0].why)
        r.whys = [e.why for e in refusals]
        raise r

def accept_msg(bd: bytes) -> bytes:
    return H("accept", bd)

def acc_pair(P, roster, body: dict, bd: bytes, sig, win=None) -> tuple:

    sig = sig if isinstance(sig, bytes) else bytes.fromhex(sig)
    if not getattr(P, "sign_epoch", False):
        return accept_msg(bd), sig
    if len(sig) <= EPOCH_BYTES:
        raise ValueError("approval too short to name its epoch (sign_epoch)")
    es = int.from_bytes(sig[-EPOCH_BYTES:], "big")
    try:
        body["new_head"]["epoch"]
    except (KeyError, TypeError, IndexError) as x:
        raise ValueError(f"approval of a malformed body ({type(x).__name__})")
    if not in_window(P, epoch_window(P, roster, body) if win is None else win, es):
        raise ValueError("approval names an epoch of signing outside the new head's epoch to now (sign_epoch)")
    return at_epoch(accept_msg(bd), es), sig[:-EPOCH_BYTES]

def acc_sign(P, roster, sk, bd: bytes) -> str:

    if getattr(P, "sign_epoch", False):
        es = roster.current()
        return (sk.sign(at_epoch(accept_msg(bd), es)).signature + es.to_bytes(EPOCH_BYTES, "big")).hex()
    return sk.sign(accept_msg(bd)).signature.hex()

RDW_KEY = "rdw:"
SLOT_LIMIT = 0xFFFFFFFF

def slot_cap(P) -> int:

    return SLOT_LIMIT if P.no_cap else P.chain_cap

def admission_why(P, body: dict, roster) -> "str | None":

    try:
        old, new = body["old_head"], body["new_head"]
        if new["index"] != old["index"] + 1 or new["account"] != old["account"] or new.get("genesis") or \
                new.get("beacon") != old.get("beacon"):
            return "the new head does not follow the old head"
        if roster is not None:
            check_epoch(P, roster, new)
        if P.fixes["admission"] and new["index"] > slot_cap(P):
            return "chain cap reached"
        if P.fixes["admission"] and not (is_hidden(body) and toll_field(P)) and \
                not (_int(body["fee"]) and body["fee"] >= fee_for(P, body["outputs"],
                                                                                    body_rate(P, roster, body),
                                                                                    body_form(P, body))):
            return "fee too low"

        if is_hidden(body):
            if P.hidden_amounts and P.fixes["zk_exact"] and body_shape_ok(body):
                extra = set(body) - {"zk", "old_head", "new_head", "fee", "profile", "outputs", "folds", "band",
                                     "epoch", "roster", "places"} - ({"due"} if P.third_band else set()) - toll_field(P) - _pq_hfield(P, body)
                rate = body_rate(P, roster, body)
                why = "a field the rules do not read" if extra else \
                    hidden.exact_why(body, body["zk"], rate, P.compact_proofs, hidden_bits(P), table_cap_units(P, rate), toll_rule(P, rate))
                if why:
                    return why
                if toll_agg(P):
                    from . import tollagg
                    shp = body_deal_shape(P, roster, body)
                    if shp is None or not tollagg.well_formed(body.get("toll_deal"), *shp):
                        return "the toll deal is not well formed"
        elif P.fixes["open_exact"] and (set(body) - ({"due"} if P.third_band else set()) - _pq_field(P, body) != OPEN_BODY_FIELDS or
                                        any(len(o["payee"]) > 64 for o in body["outputs"])):
            return "a field the rules do not read, or a payee longer than an account name"
    except Refused as e:
        return e.why
    except (KeyError, TypeError, ValueError):
        return "malformed body"
    return None

def proof_fails_on_body(P, roster, body: dict) -> bool:

    folds = body.get("folds")
    if not isinstance(folds, list) or not all(isinstance(d, dict) for d in folds):
        return True
    nuls = [d.get("nul") for d in folds]
    if not all(isinstance(x, str) for x in nuls):
        return True
    if P.fixes["verifier_recheck_folds"] and (len(set(nuls)) != len(nuls) or len(nuls) > P.max_fold):
        return True
    values = [d.get("c") if is_hidden(body) and d.get("kind") == "credit" else d.get("amount") for d in folds]
    try:
        return bool(Proof.check(P, body, values, roster))
    except Exception:
        return True

def bad_proof_payer(P, roster, cert) -> "str | None":

    try:
        cert = deser(ser(cert))
        acct = cert.body["old_head"]["account"]
        if not isinstance(cert.owner, dict) or owner_sig_ok(cert.owner, owner_msg_of(P, cert), acct):
            return None
        return acct if proof_fails_on_body(P, roster, cert.body) else None
    except Exception:
        return None

def convict_payer(P, roster, cert) -> "str | None":

    if not getattr(P, "payer_convict", False):
        return None
    acct = bad_proof_payer(P, roster, cert)
    if acct is None:
        return None
    with roster.burn_lock:
        if acct not in roster.convicted:
            roster.convicted[acct] = body_digest(cert.body).hex()
            _burn_payer(P, roster, acct, cert.body["old_head"].get("balance"))
    return acct

def _burn_payer(P, roster, acct, bal) -> None:

    if not getattr(P, "payer_burn", True):
        roster.account_burned[acct] = 0
        return
    roster.account_burned[acct] = bal if _int(bal) else None
    if _int(bal):
        roster.burned += bal

def _released_names(cert) -> set:

    out = set()
    rels = list(cert.releases or []) if isinstance(cert.releases, list) else []
    for f in (cert.folds or []):
        if isinstance(f, dict) and isinstance(f.get("releases"), list):
            rels += f["releases"]
        if isinstance(f, dict) and isinstance(f.get("release_body"), dict):
            rels.append({"body": f["release_body"]})
    for x in rels:
        try:
            out.add(body_digest(x["body"]).hex())
        except Exception:
            pass
    return out

def double_body_payer(P, roster, a, b) -> "str | None":

    try:
        ca = deser(a if isinstance(a, (bytes, str)) else ser(a))
        cb = deser(b if isinstance(b, (bytes, str)) else ser(b))
        oa, ob = ca.body["old_head"], cb.body["old_head"]
        acct = oa["account"]
        if not same_head(P, oa, ob) or ob["account"] != acct:
            return None
        da, db = body_digest(ca.body), body_digest(cb.body)
        if da == db or seed_content(ca.body) == seed_content(cb.body):
            return None
        for c in (ca, cb):
            if not isinstance(c.owner, dict) or owner_sig_ok(c.owner, owner_msg_of(P, c), acct):
                return None
        if getattr(P, "head_release_check", False):
            for c in (ca, cb):
                if not releases_complete(P, c):
                    return None
            for c, other in ((cb, da), (ca, db)):
                if not (isinstance(c.owner, dict) and "rd" in c.owner):
                    continue
                for rel in carried_release_list(c):
                    try:
                        if body_digest(rel["body"]) != other:
                            continue
                        if abandonment_ok(P, roster, rel, acct, rel_binding(P, rel)) is None:
                            return None
                    except Exception:
                        continue
            return acct
        if da.hex() in _released_names(cb) or db.hex() in _released_names(ca):
            return None
        return acct
    except Exception:
        return None

def convict_double(P, roster, a, b) -> "str | None":

    if not (getattr(P, "head_convict", False) and getattr(P, "payer_convict", False)):
        return None
    acct = double_body_payer(P, roster, a, b)
    if acct is None:
        return None
    ca = deser(a if isinstance(a, (bytes, str)) else ser(a))
    with roster.burn_lock:
        if acct not in roster.convicted:
            roster.convicted[acct] = body_digest(ca.body).hex()
            _burn_payer(P, roster, acct, ca.body["old_head"].get("balance"))
            roster.__dict__.setdefault("double_evidence", {})[acct] = (
                a if isinstance(a, (bytes, str)) else ser(a), b if isinstance(b, (bytes, str)) else ser(b))
    return acct

def payer_convicted(P, roster, head: dict) -> bool:

    return bool(getattr(P, "payer_convict", False)) and head.get("account") in getattr(roster, "convicted", {})

def caught_closed(P, holder, head: dict) -> bool:

    if not getattr(P, "caught_close", False):
        return False
    closed = getattr(holder, "closed_slots", None)
    return bool(closed) and head_digest(head) in closed

def roster_fund(P, roster):

    if not getattr(P, "withdrawal_fund", False):
        raise Refused("withdrawal_fund is off")
    f = roster.__dict__.get("withdrawal_fund_obj")
    if f is None:
        from . import fund as fundmod
        f = roster.__dict__["withdrawal_fund_obj"] = fundmod.WithdrawalFund(P.fund_seed)
    return f

def fund_bounty(P, roster, ref: str, amount) -> "dict | None":

    if not (getattr(P, "fund_payouts", False) and getattr(P, "withdrawal_fund", False)) or not _int(amount) or \
            amount <= 0:
        return None
    return roster_fund(P, roster).pay("bounty", ref, amount)

def bounty_set_on(P) -> bool:

    return getattr(P, "bounty_set", 0) > 0 and getattr(P, "fund_payouts", False) and \
        getattr(P, "withdrawal_fund", False)

def report_caught(P, roster, net, cert, finder: str) -> "dict | None":

    if not getattr(P, "caught_close", False) or cert is None:
        return None
    acct = bad_proof_payer(P, roster, cert)
    if acct is None:
        return None
    hd = head_digest(cert.body["old_head"])
    bd = body_digest(cert.body)
    with roster.burn_lock:
        book = roster.__dict__.setdefault("caught", {})
        rec = book.get(hd)
        if rec is None:
            convict_payer(P, roster, cert)
            bal = roster.account_burned.get(acct)
            from fractions import Fraction
            share = int(bal * Fraction(str(P.finder_share))) if _int(bal) else None
            if bounty_set_on(P):
                share = None
            anon = getattr(P, "bounty_anon", False)
            if anon:
                finder = _finder_tag(roster, net, finder, bd, P)
            bounty = roster.__dict__.setdefault("bounty", {})
            if share is not None and not anon:
                bounty[finder] = bounty.get(finder, 0) + share
                roster.bounty_paid = getattr(roster, "bounty_paid", 0) + share
                fund_bounty(P, roster, "caught:" + hd.hex(), share)
            rec = book[hd] = {"account": acct, "body": bd.hex(), "finder": finder, "share": share, "reports": 0,
                              "reached": 0}
            if anon:
                rec.update(finder=None, claims={}, closed=False, claimed=None)
            if getattr(P, "caught_return", False):
                roster.__dict__.setdefault("caught_log", []).append(cert)
        if getattr(P, "bounty_anon", False) and "claims" in rec:
            tag = _finder_tag(roster, net, finder, bd, P)
            seq = roster.__dict__.setdefault("bounty_commits", {}).get(bounty_commit(bd, tag))
            if seq is not None and not rec["closed"] and tag not in rec["claims"]:
                rec["claims"][tag] = seq
        rec["reports"] += 1
    reached = 0
    for c in list(getattr(net, "checkers", {}).values()):
        if c.behavior == "silent":
            continue
        if caught_take(P, roster, c, cert, checked=True):
            reached += 1
    with roster.burn_lock:
        rec["reached"] = max(rec["reached"], reached)
    return rec

def bounty_tag(secret: bytes) -> str:

    return "bty:" + H("ecash2/bounty-tag", secret).hex()

def bounty_key(secret: bytes):

    from nacl.signing import SigningKey
    return SigningKey(H("ecash2/bounty-key", secret))

def bounty_tag_vk(vk: bytes) -> str:

    return "bty:" + H("ecash2/bounty-tag-key", vk).hex()

def bounty_tag_of(P, secret: bytes) -> str:

    if getattr(P, "bounty_bound", False):
        return bounty_tag_vk(bounty_key(secret).verify_key.encode())
    return bounty_tag(secret)

def bounty_claim_msg(head: dict, to_account: str) -> bytes:
    return H("ecash2/bounty-claim", head_digest(head), to_account)

def make_bounty_claim(secret: bytes, head: dict, to_account: str) -> dict:

    k = bounty_key(secret)
    return {"vk": k.verify_key.encode().hex(), "sig": k.sign(bounty_claim_msg(head, to_account)).signature.hex(),
            "to": to_account}

def accept_bounty_claim(P, roster, head: dict, claim) -> "int | None":

    if not (getattr(P, "bounty_anon", False) and getattr(P, "bounty_bound", False)):
        return None
    try:
        from nacl.signing import VerifyKey
        vk, to = bytes.fromhex(claim["vk"]), claim["to"]
        if type(to) is not str:
            return None
        VerifyKey(vk).verify(bounty_claim_msg(head, to), bytes.fromhex(claim["sig"]))
    except Exception:
        return None
    with roster.burn_lock:
        rec = getattr(roster, "caught", {}).get(head_digest(head))
        if rec is None or not rec.get("closed") or rec.get("claimed") is not None or rec.get("share") is None:
            return None
        if rec.get("finder") is None or bounty_tag_vk(vk) != rec["finder"]:
            return None
        rec["claimed"] = to
        credit = roster.__dict__.setdefault("bounty_credit", {})
        credit[to] = credit.get(to, 0) + rec["share"]
        roster.bounty_paid = getattr(roster, "bounty_paid", 0) + rec["share"]
        fund_bounty(P, roster, "caught:" + head_digest(head).hex(), rec["share"])
        return rec["share"]

def bounty_commit(body_digest_: bytes, tag: str) -> str:

    return H("ecash2/bounty-commit", body_digest_, tag).hex()

def post_bounty_commit(P, roster, commit: str) -> "int | None":

    if not getattr(P, "bounty_anon", False):
        return None
    with roster.burn_lock:
        book = roster.__dict__.setdefault("bounty_commits", {})
        if commit not in book:
            book[commit] = len(book)
        return book[commit]

def _finder_tag(roster, net, finder, bd: bytes, P=None) -> str:

    f = str(finder)
    if f.startswith("bty:"):
        return f
    holder = (getattr(net, "checkers", {}) or {}).get(f) if net is not None else None
    sec = getattr(holder, "_bounty_secret", None) if holder is not None else None
    if sec is None:
        sec = os.urandom(32)
        if holder is not None:
            holder._bounty_secret = sec
    tag = bounty_tag_of(P, sec)
    book = roster.__dict__.setdefault("bounty_commits", {})
    c = bounty_commit(bd, tag)
    if c not in book:
        book[c] = len(book)
    return tag

def close_bounty_claims(P, roster, head: dict) -> "str | None":

    if not getattr(P, "bounty_anon", False):
        return None
    with roster.burn_lock:
        rec = getattr(roster, "caught", {}).get(head_digest(head))
        if rec is None or "claims" not in rec:
            return None
        rec["closed"] = True
        rec["finder"] = min(rec["claims"], key=rec["claims"].get) if rec["claims"] else None
        return rec["finder"]

def claim_bounty(P, roster, head: dict, secret: bytes, to_account: str) -> "int | None":

    if not getattr(P, "bounty_anon", False):
        return None
    if getattr(P, "bounty_bound", False):
        return accept_bounty_claim(P, roster, head, make_bounty_claim(secret, head, to_account))
    with roster.burn_lock:
        rec = getattr(roster, "caught", {}).get(head_digest(head))
        if rec is None or not rec.get("closed") or rec.get("claimed") is not None or rec.get("share") is None:
            return None
        if rec.get("finder") is None or bounty_tag(secret) != rec["finder"]:
            return None
        rec["claimed"] = to_account
        credit = roster.__dict__.setdefault("bounty_credit", {})
        credit[to_account] = credit.get(to_account, 0) + rec["share"]
        roster.bounty_paid = getattr(roster, "bounty_paid", 0) + rec["share"]
        fund_bounty(P, roster, "caught:" + head_digest(head).hex(), rec["share"])
        return rec["share"]

def caught_take(P, roster, holder, cert, checked: bool = False) -> bool:

    if not getattr(P, "caught_close", False) or getattr(holder, "behavior", "honest") == "rotten":
        return False
    if not checked and bad_proof_payer(P, roster, cert) is None:
        return False
    with roster.burn_lock:
        closed = holder.__dict__.setdefault("closed_slots", {})
        closed.setdefault(head_digest(cert.body["old_head"]), body_digest(cert.body))
    return True

def caught_catch_up(P, roster, holder) -> int:

    if not getattr(P, "caught_return", False) or getattr(holder, "behavior", "honest") == "rotten":
        return 0
    log = getattr(roster, "caught_log", None)
    seen = holder.__dict__.get("caught_seen", 0)
    if not log or seen >= len(log):
        return 0
    with roster.burn_lock:
        new = list(log[seen:])
        holder.caught_seen = seen + len(new)
    for cert in new:
        if not caught_closed(P, holder, cert.body["old_head"]):
            caught_take(P, roster, holder, cert, checked=False)
    return len(new)

def refuse2_msg(account: str, did: bytes, bd: bytes, seat: str) -> bytes:

    return H("refuse2", account, did, "refuse", 1, bd, seat)

def refuse2_sign(P, roster, sk, ke, account: str, did: bytes, bd: bytes, seat: str) -> str:

    m = refuse2_msg(account, did, bd, seat)
    if getattr(P, "refuse_epoch", False):
        es = roster.current()
        return (sk(es).sign(at_epoch(m, es)).signature + es.to_bytes(EPOCH_BYTES, "big")).hex()
    return sk(ke).sign(m).signature.hex()

def refuse2_sig_ok(P, roster, cert, seat: str, account: str, did: bytes, bd: bytes, sig) -> bool:

    try:
        raw = bytes.fromhex(sig)
        m = refuse2_msg(account, did, bd, seat)
        if getattr(P, "refuse_epoch", False):
            if len(raw) != 64 + EPOCH_BYTES:
                return False
            es = int.from_bytes(raw[64:], "big")
            if not in_window(P, epoch_window(P, roster, cert.body), es):
                return False
            vk = roster.key(es, seat)
            if vk is None:
                return False
            vk.verify(at_epoch(m, es), raw[:64])
            return True
        roster.key(key_epoch(P, roster, cert.body), seat).verify(m, raw)
        return True
    except Exception:
        return False

def _replacement_nodes(roster, places, slot: bytes = b"") -> set:

    book = getattr(roster, "strike_book", None)
    out = set()
    for x in places:
        y = book.rep(slot, x) if book is not None else None
        out.add(node_key(roster, book.repe(slot, x, roster.current()), y) if y is not None else None)
    return out

def acceptance_ok(P, roster, cert: "Certificate | None", check_wires: bool = True) -> str | None:

    if not P.fixes["predecessor_acceptance"] or cert is None:
        return None
    passon_settle(P, roster, cert)
    if objected(P, roster, cert):
        return "a checker's refusal of this payment holds: it is stopped"
    head = cert.spent_head()
    if head.get("genesis") and not P.fixes["opening_acceptance"]:
        return None
    acc = cert.accept if isinstance(cert.accept, dict) else {}
    e = key_epoch(P, roster, cert.body)
    checks = Checks()
    for seat in verifier_places(P, roster, head):
        vk, sig = roster.key(e, seat), acc.get(seat)
        if vk is None or not isinstance(sig, str):
            continue
        try:
            checks.add(seat, vk, *acc_pair(P, roster, cert.body, cert.digest(), sig))
        except (BadSignatureError, ValueError):
            continue
    nodes = getattr(P, "distinct_nodes", False)
    count = (lambda xs: node_count(roster, e, xs)) if nodes else len
    valid = checks.valid()
    once = getattr(P, "place_once", False) and getattr(P, "strike", False) and getattr(P, "strike_verifier", False)
    if once:
        book = getattr(roster, "strike_book", None)
        slot = head_digest(head)
        struck = book.struck_nodes.get(slot, ()) if book is not None else ()
        if struck and book.paid.get(slot) != cert.digest():
            valid = [s for s in valid if s not in struck]

    good = count(valid)
    if good < P.u and getattr(P, "strike", False) and getattr(P, "strike_verifier", False):
        from .strike import replaced_acceptors
        rep = replaced_acceptors(P, roster, cert)
        if once:
            rep = [x for x in rep if x not in set(valid)]
        if nodes and getattr(P, "restrike", False):
            from .strike import acceptor_links
            links = acceptor_links(P, roster, cert)
            rn = {node_key(roster, links[x][1], links[x][0]) for x in rep if x in links} - {None}
            good = len({node_key(roster, e, x) for x in valid} | rn)
        else:
            good = len(set(valid) | set(rep)) if not nodes else \
                len({node_key(roster, e, x) for x in valid} | _replacement_nodes(roster, rep, head_digest(cert.body["old_head"])) - {None})
    if good < P.u:
        return f"only {good} acceptances of the {P.u} needed from {P.v} verifiers" + \
            ("" if nodes else "")
    if P.fixes["wire_once"] and check_wires:
        binding = fold_binding(P, head, binding_digest(cert.body)).hex()
        for d in cert.body["folds"]:
            if d["kind"] == "wire" and roster.wire_consumed.get(d["nul"]) != binding:
                return "a folded wire is not recorded by the consortium as consumed by this transition"
    return None

def objection_msg(bd: bytes, seat: str) -> bytes:

    return H("objection", bd, seat)

def take_epoch_of(P, roster, body) -> int:

    if getattr(P, "take_head", False) and getattr(P, "take_epoch", False):
        try:
            ne = body["new_head"]["epoch"]
            if _int(ne) and ne >= 0:
                return ne
        except (KeyError, TypeError, IndexError):
            pass
    return roster.current()

def key_now_on(P, roster) -> bool:

    return bool(getattr(P, "key_now", False) and getattr(P, "objection_epoch", False) and
                getattr(roster, "key_rotation", False))

def objection_key_msg(bd: bytes, seat: str, ks: int) -> bytes:

    return H("objection-key", objection_msg(bd, seat), ks.to_bytes(EPOCH_BYTES, "big"))

def objection_epochs(sig) -> "tuple | None":

    try:
        raw = bytes.fromhex(sig) if isinstance(sig, str) else bytes(sig)
    except Exception:
        return None
    if len(raw) == 64 + EPOCH_BYTES:
        return int.from_bytes(raw[64:], "big"), None
    if len(raw) == 64 + 2 * EPOCH_BYTES:
        return int.from_bytes(raw[64:64 + EPOCH_BYTES], "big"), int.from_bytes(raw[64 + EPOCH_BYTES:], "big")
    return None

def objection_sign(P, roster, sk, bd: bytes, seat: str, taken: "int | None" = None,
                   key_e: "int | None" = None) -> "str | None":

    if not getattr(P, "objection_epoch", False):
        return None
    es = taken if getattr(P, "take_epoch", False) and _int(taken) else roster.current()
    if key_now_on(P, roster):
        ks = key_e if _int(key_e) and key_e >= 0 else roster.current()
        return (sk.sign(at_epoch(objection_key_msg(bd, seat, ks), es)).signature +
                es.to_bytes(EPOCH_BYTES, "big") + ks.to_bytes(EPOCH_BYTES, "big")).hex()
    return (sk.sign(at_epoch(objection_msg(bd, seat), es)).signature + es.to_bytes(EPOCH_BYTES, "big")).hex()

def objection_sig_ok(P, roster, cert, seat, sig) -> bool:

    try:
        raw = bytes.fromhex(sig) if isinstance(sig, str) else None
        kn = key_now_on(P, roster)
        if raw is None or len(raw) != 64 + (2 if kn else 1) * EPOCH_BYTES:
            return False
        es = int.from_bytes(raw[64:64 + EPOCH_BYTES], "big")
        win = epoch_window(P, roster, cert.body)
        if not in_window(P, win, es):
            return False
        if seat not in verifier_places(P, roster, cert.spent_head()):
            return False
        if kn:
            ks = int.from_bytes(raw[64 + EPOCH_BYTES:], "big")
            if not win[0] - getattr(P, "key_now_back", 1) <= ks <= win[1]:
                return False
            vk = roster.key(ks, seat)
            if vk is None:
                return False
            vk.verify(at_epoch(objection_key_msg(cert.digest(), seat, ks), es), raw[:64])
            return True
        vk = roster.key(es, seat)
        if vk is None:
            return False
        vk.verify(at_epoch(objection_msg(cert.digest(), seat), es), raw[:64])
        return True
    except Exception:
        return False

def record_objection(P, roster, cert, seat, sig=None) -> bool:

    if not getattr(P, "objection_stop", False):
        return False
    if getattr(P, "objection_epoch", False) and not objection_sig_ok(P, roster, cert, seat, sig):
        return False
    try:
        if not proof_fails_on_body(P, roster, cert.body):
            return False
    except Exception:
        return False
    with roster.lock:
        roster.__dict__.setdefault("objected", {}).setdefault(cert.digest().hex(), seat)
        if getattr(P, "objection_epoch", False):
            roster.__dict__.setdefault("objection_sigs", {}).setdefault(cert.digest().hex(), (seat, sig))
    return True

def objected(P, roster, cert) -> bool:
    return bool(getattr(P, "objection_stop", False)) and \
        cert.digest().hex() in getattr(roster, "objected", {})

_PASSON_LOCK = threading.Lock()
_PASSON_POOL = None

def passon_hand(P, roster, net, req, bd: bytes, old: dict, sender=None) -> int:

    global _PASSON_POOL
    cs = getattr(net, "checkers", None) if net is not None else None
    if cs is None:
        return 0
    try:
        vps = verifier_places(P, roster, old)
    except Exception:
        return 0
    k = bd.hex()
    with _PASSON_LOCK:
        if _PASSON_POOL is None:
            from concurrent.futures import ThreadPoolExecutor
            _PASSON_POOL = ThreadPoolExecutor(max_workers=64, thread_name_prefix="ecash2-passon")
        roster.__dict__.setdefault("passon_t0", {}).setdefault(k, time.monotonic())
        roster.passon_hands = getattr(roster, "passon_hands", 0) + len(vps)
    dig = bool(getattr(P, "pass_digests", False)) and sender is not None
    if dig:
        sender.passon_out_keep(bd, req)
    n = 0
    for s in vps:
        c = cs.get(s) if hasattr(cs, "get") else None
        f = getattr(c, "passon_digest" if dig else "passon_take", None)
        if f is not None:
            _PASSON_POOL.submit(f, sender, bd) if dig else _PASSON_POOL.submit(f, req, bd)
            n += 1
    if dig:
        with _PASSON_LOCK:
            roster.passon_digest_bytes = getattr(roster, "passon_digest_bytes", 0) + 32 * n
    return n

def passon_settle(P, roster, cert) -> float:

    if not getattr(P, "checker_passon", False) or cert is None:
        return 0.0
    t = time.monotonic()
    try:
        k = cert.digest().hex()
    except Exception:
        return 0.0
    with _PASSON_LOCK:
        t0 = getattr(roster, "passon_t0", {}).get(k)
        evs = list(getattr(roster, "passon_flight", {}).get(k, ()))
    if t0 is not None:
        w = P.delta if P.passon_w < 0 else P.passon_w
        if t0 + w > t:
            time.sleep(t0 + w - t)
    end = t + P.passon_cap
    for ev in evs:
        ev.wait(max(0.0, end - time.monotonic()))
    dt = time.monotonic() - t
    with _PASSON_LOCK:
        roster.passon_waited = getattr(roster, "passon_waited", 0.0) + dt
    return dt

def wires_recorded(P, roster, cert) -> str | None:

    if not P.fixes["wire_once"]:
        return None
    folds = cert.body.get("folds") or []
    if P.fixes["wires_recorded_shape"] and (not isinstance(folds, list) or
                                            not all(isinstance(d, dict) for d in folds)):
        return "the paying transition's fold list is malformed"
    if not any(isinstance(d, dict) and d.get("kind") == "wire" for d in folds):
        return None
    binding = fold_binding(P, cert.spent_head(), binding_digest(cert.body)).hex()
    for d in folds:
        if d.get("kind") == "wire" and roster.wire_consumed.get(d.get("nul")) != binding:
            return "a wire the paying transition folds is not recorded as consumed by it"
    return None

def auth_msg(nul: bytes, consumer: str, binding: bytes) -> bytes:
    return H("recipient-auth", nul, consumer, binding)

def account_of(owner_vk: bytes) -> str:
    return H("account-owner", owner_vk).hex()

def dual_account_of(ed_vk: bytes, ots_account: str) -> str:

    return H("account-owner-dual", ed_vk, bytes.fromhex(ots_account)).hex()

def owner_sig_ok(a: dict, msg: bytes, account: str) -> str | None:

    try:
        vk, sig = bytes.fromhex(a["vk"]), bytes.fromhex(a["sig"])
        if a.get("ots"):
            if len(vk) != 64:
                return "key"
            hacct = hashsig.account_of(vk[:32], vk[32:])
            if (dual_account_of(bytes.fromhex(a["ed"]), hacct) if "ed" in a else hacct) != account:
                return "key"
            return None if hashsig.verify(vk, msg, sig) else "sig"
        if (dual_account_of(vk, a["pq"]) if "pq" in a else account_of(vk)) != account:
            return "key"
        VerifyKey(vk).verify(msg, sig)
    except (BadSignatureError, ValueError, TypeError, KeyError, AttributeError):
        return "sig"
    return None

def recipient_auth_ok(P, fold, nul: bytes, consumer: str, binding: bytes) -> str | None:

    if not P.fixes["recipient_auth"]:
        return None
    a = fold.get("auth")
    why = owner_sig_ok(a, auth_msg(nul, consumer, binding), consumer) if isinstance(a, dict) else "sig"
    if why == "key":
        return "the authorization is not the recipient's"
    return "no valid authorization by the recipient" if why else None

def owner_msg(bd: bytes) -> bytes:
    return H("owner-spend", bd)

def carried_release_list(cert) -> list:

    out = list(cert.releases) if isinstance(getattr(cert, "releases", None), list) else []
    for f in (getattr(cert, "folds", None) or []):
        if isinstance(f, dict) and isinstance(f.get("releases"), list):
            out += f["releases"]
    return out

def releases_digest(rels: list) -> bytes:
    return H("owner-releases", canon(rels))

def owner_msg_of(P, cert) -> bytes:

    bd = body_digest(cert.body)
    a = cert.owner
    if getattr(P, "head_release_check", False) and isinstance(a, dict) and "rd" in a:
        return H("owner-spend-rel", bd, bytes.fromhex(a["rd"]))
    return owner_msg(bd)

def releases_complete(P, cert) -> bool:

    a = cert.owner
    if not (getattr(P, "head_release_check", False) and isinstance(a, dict) and "rd" in a):
        return True
    try:
        return releases_digest(carried_release_list(cert)).hex() == a["rd"]
    except Exception:
        return False

def with_carried_releases(P, light, full):

    if getattr(P, "head_release_check", False) and isinstance(full.owner, dict) and "rd" in full.owner:
        light.releases = carried_release_list(full)
    return light

def owner_auth_ok(P, cert, roster=None) -> str | None:

    if not P.fixes["owner_auth"]:
        return None
    a = cert.owner
    try:
        why = owner_sig_ok(a, owner_msg_of(P, cert), cert.body["old_head"]["account"]) \
            if isinstance(a, dict) else "sig"
    except (ValueError, TypeError, KeyError, AttributeError):
        why = "sig"
    if why == "key":
        return "the transition is not authorized by the account's owner"
    if why:
        return "no valid authorization by the account's owner"
    floor = getattr(P, "pq_owner_from", None)
    if floor is not None and roster is not None and not a.get("ots") and pay_value(P, cert.body, roster) >= floor:
        return "a payment from the quantum-resistant floor needs the owner's hash signature"
    return None

def pay_value(P, body, roster=None) -> int:

    try:
        if is_hidden(body):
            band = body.get("band")
            return usd_up(band[0], body_rate(P, roster, body)) if isinstance(band, list) and len(band) == 2 else 0
        return usd_up(sum(o["amount"] for o in body["outputs"]), body_rate(P, roster, body))
    except (Refused, KeyError, TypeError, ValueError, IndexError):
        return 0

def cert_valid(P, roster, cert: Certificate) -> str | None:

    why = sigs_ok(P, roster, cert) or owner_auth_ok(P, cert, roster)
    if why:
        return why
    old = cert.body["old_head"]
    if old.get("genesis"):
        if cert.prev is not None or not genesis_ok(roster, old, P):
            return "bad opening"
        if not opening_folds_beacon_wire(P, roster, cert.body):
            return "the opening does not fold the wire that bought its beacon"
        return None
    if cert.prev is None:
        return "missing predecessor"
    if not same_head(P, cert.prev.body["new_head"], old):
        return "the predecessor's new head is not this payment's old head"
    why = sigs_ok(P, roster, cert.prev)
    return "predecessor: " + why if why else None

def lifetime_ok(P, roster, body) -> str | None:

    if not P.fixes["account_lifetime"]:
        return None
    old, new = body["old_head"], body["new_head"]
    info = roster.beacon_info.get(old["beacon"])
    if info is None:
        return "the account's beacon is unknown"
    limit = info[0] + P.lifetime
    if new["epoch"] > limit + P.closing_window:
        return "the account is past its lifetime and its closing window"
    if new["epoch"] > limit or old["epoch"] > limit:
        if old.get("genesis"):
            return "an opening dated past the account's lifetime"
        shrinks = hidden.shrink_ok({k: x for k, x in body.items() if k != "zk"}, body["zk"],
                                   P.compact_proofs, hidden_bits(P)) if is_hidden(body) \
            else new["balance"] < old["balance"]
        std = 0 if is_hidden(body) and toll_field(P) else fee_for(P, body["outputs"], body_rate(P, roster, body),
                                                                   body_form(P, body))
        if body["folds"] or body["fee"] != std or not body["outputs"] or not shrinks:
            return "past its lifetime an account may only pay out: no folds, the standard fee, a smaller balance"
    return None

EXIT_PAYEE = "exit"

def evidence_epochs(P) -> int:

    return P.fold_window + P.defense_period

def wires_out(body) -> bool:

    outs = body.get("outputs") if isinstance(body, dict) else None
    return isinstance(outs, list) and any(isinstance(o, dict) and o.get("payee") == EXIT_PAYEE for o in outs)

def closes_out(P, roster, body) -> bool:

    if not P.fixes["account_lifetime"]:
        return False
    old, new = body["old_head"], body["new_head"]
    info = roster.beacon_info.get(old.get("beacon"))
    if info is None:
        return False
    limit = info[0] + P.lifetime
    return (_int(new.get("epoch")) and new["epoch"] > limit) or (_int(old.get("epoch")) and old["epoch"] > limit)

def evidence_lock_ok(P, roster, body, folds=None) -> str | None:

    if not getattr(P, "evidence_lock", False):
        return None
    if not (wires_out(body) or closes_out(P, roster, body)):
        return None
    ne, base = body["new_head"].get("epoch"), body["old_head"].get("epoch")
    if not (_int(ne) and _int(base)):
        return "evidence lock: the payment's epochs cannot be read"
    for f in folds or []:
        if not isinstance(f, dict) or f.get("kind") != "credit":
            continue
        e = getattr(f.get("cert_obj"), "body", {}).get("new_head", {}).get("epoch") \
            if isinstance(getattr(f.get("cert_obj"), "body", None), dict) else None
        if not _int(e):
            return "evidence lock: a folded credit's epoch cannot be read"
        base = max(base, e)
    if ne <= base + evidence_epochs(P):
        what = "wire out" if wires_out(body) else "close out"
        return (f"evidence lock: the account may not {what} before epoch {base + evidence_epochs(P) + 1}: a payment "
                f"of epoch {base} is still in its evidence period")
    return None

def stake_hold_epochs(P) -> int | None:

    if not getattr(P, "evidence_lock", False):
        return P.unbond_epochs
    if not P.fixes["account_lifetime"]:
        return None
    return P.lifetime + P.closing_window + P.epoch_grace + evidence_epochs(P)

def release_stake(P, roster, seat: str) -> int:

    with roster.lock:
        held = [e for e, seats in enumerate(roster.epochs) if seat in seats]
        if not held:
            raise Refused("not a seat")
        now, last = roster.current(), held[-1]
        if last == now:
            raise Refused("the seat still holds a place in the current epoch")
        hold = stake_hold_epochs(P)
        if hold is None or now <= last + hold:
            raise Refused("stake still held through the evidence period" if hold is not None else
                          "stake held: no bound on when its places can still be used (account lifetime off)")
        amount = roster.stake.get(seat, 0)
        roster.stake[seat] = 0
        return amount

def audit_selects(P, r_next: bytes, digest: bytes) -> bool:

    rate = getattr(P, "audit_rate", 0.0)
    if rate <= 0:
        return False
    return int.from_bytes(H("audit", r_next, digest), "big") < int(rate * (1 << 256))

def audit_epoch(cert) -> int | None:

    e = cert.body.get("new_head", {}).get("epoch") if isinstance(cert.body, dict) else None
    return e + 1 if _int(e) else None

def auditor_for(P, roster, cert) -> str | None:

    e = audit_epoch(cert)
    if e is None or e > roster.current():
        return None
    r = roster.rand(e)
    d = cert.digest()
    if not audit_selects(P, r, d):
        return None
    seats = [s for s in roster.epochs[e] if s not in roster.tombstoned]
    return min(seats, key=lambda s: H("auditor", r, d, s)) if seats else None

def valid_approvers(P, roster, cert) -> list:

    try:
        acc = cert.accept if isinstance(cert.accept, dict) else {}
        e = key_epoch(P, roster, cert.body)
        checks = Checks()
        for seat in verifier_places(P, roster, cert.spent_head()):
            vk, sig = roster.key(e, seat), acc.get(seat)
            if vk is None or not isinstance(sig, str):
                continue
            try:
                checks.add(seat, vk, *acc_pair(P, roster, cert.body, cert.digest(), sig))
            except (BadSignatureError, ValueError):
                continue
        return sorted(checks.valid())
    except Exception:
        return []

def audit_finding(P, roster, cert) -> list | None:

    try:
        named = false_proof_signers(P, roster, cert)
    except Exception:
        return None
    if named and getattr(P, "audit_names_checkers", False):
        named = valid_approvers(P, roster, cert)
    return sorted(named) if named else None

def account_end(P, roster, beacon):

    info = roster.beacon_info.get(beacon)
    return None if info is None else info[0] + P.lifetime + P.closing_window

def credit_cover_end(P, roster, beacon):

    end = account_end(P, roster, beacon)
    return None if end is None else end + P.epoch_grace + P.fold_window

def credit_life_ok(P, roster, beacon, dated) -> str | None:

    if not P.credit_life:
        return None
    end = account_end(P, roster, beacon)
    if end is None:
        return "the credit's paying account has no known beacon"
    if not isinstance(dated, int) or dated > end:
        return "credit dated past its paying account's end"
    return None

def same_head(P, a: dict, b: dict) -> bool:
    if P.fixes["canonical_types"]:
        return head_shape_ok(a) and head_shape_ok(b) and head_digest(a) == head_digest(b)
    return a == b

def ser(cert) -> bytes:
    def d(c):
        if c is None:
            return None
        return {"body": c.body, "sigs": c.sigs, "skips": c.skips, "prev": d(c.prev), "folds": ser_folds(c.folds),
                "accept": c.accept, "owner": c.owner, "releases": c.releases}
    return canon(d(cert))

def ser_folds(folds):
    if folds is None:
        return None
    out = []
    for f in folds:
        g = dict(f)
        for k in ("cert_obj", "spent_by"):
            if isinstance(g.get(k), Certificate):
                g[k] = json.loads(ser(g[k]))
            elif isinstance(g.get(k), list):
                g[k] = [json.loads(ser(x)) if isinstance(x, Certificate) else x for x in g[k]]
        out.append(g)
    return out

def deser(blob):
    def c(o):
        if o is None:
            return None
        folds = None
        if o.get("folds") is not None:
            folds = []
            for f in o["folds"]:
                g = dict(f)
                for k in ("cert_obj", "spent_by"):
                    if isinstance(g.get(k), dict):
                        g[k] = c(g[k])
                    elif isinstance(g.get(k), list):
                        g[k] = [c(x) if isinstance(x, dict) else x for x in g[k]]
                folds.append(g)
        return Certificate(o["body"], o["sigs"], o["skips"], c(o["prev"]), folds, o.get("accept"), o.get("owner"),
                           o.get("releases"))
    return c(json.loads(blob)) if blob else None

def one_hex(t) -> str:

    return bytes.fromhex(t).hex()

def tidy(cert) -> "Certificate":

    try:
        sigs = {s: dict(v, sig=one_hex(v["sig"])) for s, v in cert.sigs.items()}
        acc = None if cert.accept is None else {s: one_hex(v) for s, v in cert.accept.items()}
        return Certificate(cert.body, sigs, cert.skips, cert.prev, cert.folds, acc, dict(cert.owner, sig=one_hex(cert.owner["sig"])),
                           cert.releases)
    except Exception:
        return cert

NEST_MAX = 1000

def size_ok(P, *things, most=None):

    if not P.fixes["entry_size"]:
        return 0
    n, todo, most = 0, [iter(things)], most or P.request_bytes
    while todo:
        for o in todo[-1]:
            more = None
            if isinstance(o, str):
                n += 2 + len(o)
            elif isinstance(o, int):
                n += 1 + max(0, o.bit_length() - 1) * 3 // 10 if o.bit_length() < 4096 else most + 1
            elif isinstance(o, dict):
                n, more = n + 2 + len(o), (y for kv in o.items() for y in kv)
            elif isinstance(o, (list, tuple)):
                n, more = n + 2 + len(o), iter(o)
            elif isinstance(o, Certificate):
                n, more = n + 10, iter((o.body, o.sigs, o.skips, o.prev, o.folds, o.accept, o.owner, o.releases))
            else:
                n += 2 + (len(o) if isinstance(o, bytes) else 8)
            if n > most or len(todo) > NEST_MAX:
                raise Refused("the request is too large")
            if more is not None:
                todo.append(more)
                break
        else:
            todo.pop()
    return n

def cert_copy(P, cert) -> "Certificate":

    size_ok(P, cert)
    if not P.fixes["entry_snapshot"]:
        return cert
    try:
        c = deser(ser(cert))
    except Exception:
        c = None
    if c is None:
        raise Refused("malformed certificate")
    return c

def fold_copy(P, fold):

    size_ok(P, fold)
    if not P.fixes["entry_snapshot"]:
        return fold
    try:
        return deser(canon({"body": None, "sigs": None, "skips": None, "prev": None, "folds": ser_folds([fold])})).folds[0]
    except Exception:
        raise Refused("malformed fold")

MAX_DEPTH = 64

def check_depth(P) -> int:

    return P.max_depth if P.fixes.get("depth_one_rule") else MAX_DEPTH

def nest_ok(o, limit: int) -> bool:

    todo = [(o, 1)]
    while todo:
        x, d = todo.pop()
        if d > limit:
            return False
        if isinstance(x, Certificate):
            todo.extend((y, d + 1) for y in (x.body, x.sigs, x.skips, x.prev, x.folds, x.accept, x.owner, x.releases))
        elif isinstance(x, dict):
            todo.extend((y, d + 1) for y in x.values())
        elif isinstance(x, (list, tuple)):
            todo.extend((y, d + 1) for y in x)
    return True

def depth_ok(o, limit: int = MAX_DEPTH) -> bool:

    todo = [(o, 1)]
    while todo:
        x, d = todo.pop()
        if d > limit:
            return False
        if isinstance(x, dict):
            todo.extend((y, d + 1) for y in x.values())
        elif isinstance(x, (list, tuple)):
            todo.extend((y, d + 1) for y in x)
    return True

def blob_depth_ok(blob, limit: int = MAX_DEPTH) -> bool:

    if blob is None:
        return True
    if isinstance(blob, (bytes, bytearray)):
        blob = bytes(blob).decode("utf-8", "replace")
    if not isinstance(blob, str):
        return False
    d, inq, esc = 0, False, False
    for ch in blob:
        if inq:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                inq = False
        elif ch == '"':
            inq = True
        elif ch in "[{":
            d += 1
            if d > limit:
                return False
        elif ch in "]}":
            d -= 1
    return True

class Memory:

    def __init__(self, path: str):
        self.path = path
        self.db = sqlite3.connect(path, isolation_level=None, check_same_thread=False)
        if path != ":memory:":
            self.db.execute("PRAGMA journal_mode=WAL")
        self.db.execute("PRAGMA synchronous=FULL")
        self.db.execute("CREATE TABLE IF NOT EXISTS claim (k BLOB PRIMARY KEY, body BLOB, serial INTEGER, sig BLOB,"
                        " cert BLOB)")
        self.db.execute("CREATE TABLE IF NOT EXISTS open (k BLOB PRIMARY KEY, amount TEXT, till INTEGER)")
        self.db.execute("CREATE TABLE IF NOT EXISTS meta (k TEXT PRIMARY KEY, v INTEGER)")
        self.db.execute("CREATE TABLE IF NOT EXISTS notice (k BLOB PRIMARY KEY, a BLOB, b BLOB)")
        self.lock = threading.Lock()

    def locked(self) -> dict:

        with self.lock:
            return {k: (int(a), t) for k, a, t in self.db.execute("SELECT k, amount, till FROM open")}

    def unlock(self, keys):
        with self.lock:
            self.db.executemany("DELETE FROM open WHERE k=?", [(k,) for k in keys])

    def claim(self, key: bytes, body: bytes, make_sig, cert_blob: bytes = b"", lock=None):

        with self.lock:
            self.db.execute("BEGIN IMMEDIATE")
            try:
                row = self.db.execute("SELECT body, serial, sig, cert FROM claim WHERE k=?", (key,)).fetchone()
                if row:
                    self.db.execute("COMMIT")
                    if row[0] == body:
                        return ("same", row[1], row[2])
                    return ("conflict", row[1], row[2], row[0], row[3])
                r = self.db.execute("SELECT v FROM meta WHERE k='serial'").fetchone()
                serial = (r[0] if r else 0) + 1
                sig = make_sig(serial)
                self.db.execute("INSERT INTO claim VALUES (?,?,?,?,?)", (key, body, serial, sig, cert_blob))
                self.db.execute("INSERT OR REPLACE INTO meta VALUES ('serial', ?)", (serial,))
                if lock is not None:
                    self.db.execute("INSERT OR REPLACE INTO open VALUES (?,?,?)", (key, str(lock[0]), lock[1]))
                self.db.execute("COMMIT")
                return ("new", serial, sig)
            except BaseException:
                self.db.execute("ROLLBACK")
                raise

    def reclaim(self, key: bytes, old_body: bytes, body: bytes, make_sig):

        with self.lock:
            self.db.execute("BEGIN IMMEDIATE")
            try:
                row = self.db.execute("SELECT body, serial, sig, cert FROM claim WHERE k=?", (key,)).fetchone()
                if row is None or row[0] != old_body:
                    self.db.execute("COMMIT")
                    if row is not None and row[0] == body:
                        return ("same", row[1], row[2])
                    return ("conflict",) + ((row[1], row[2], row[0], row[3]) if row else (0, b"", b"", b""))
                r = self.db.execute("SELECT v FROM meta WHERE k='serial'").fetchone()
                serial = (r[0] if r else 0) + 1
                sig = make_sig(serial)
                self.db.execute("UPDATE claim SET body=?, serial=?, sig=?, cert=? WHERE k=?", (body, serial, sig, b"", key))
                self.db.execute("INSERT OR REPLACE INTO meta VALUES ('serial', ?)", (serial,))
                self.db.execute("DELETE FROM open WHERE k=?", (key,))
                self.db.execute("COMMIT")
                return ("new", serial, sig)
            except BaseException:
                self.db.execute("ROLLBACK")
                raise

    def claim_each(self, groups) -> bool:

        with self.lock:
            self.db.execute("BEGIN IMMEDIATE")
            try:
                free = [next((k for k in g if self.db.execute("SELECT 1 FROM claim WHERE k=?", (k,)).fetchone() is None), None) for g in groups]
                if None not in free:
                    self.db.executemany("INSERT INTO claim VALUES (?,?,?,?,?)", [(k, b"", 0, b"", b"") for k in free])
                self.db.execute("COMMIT")
                return None not in free
            except BaseException:
                self.db.execute("ROLLBACK")
                raise

    def note(self, key: bytes, a: bytes, b: bytes):

        with self.lock:
            self.db.execute("INSERT OR IGNORE INTO notice VALUES (?,?,?)", (key, a, b))

    def noted(self, key: bytes):
        with self.lock:
            return self.db.execute("SELECT a, b FROM notice WHERE k=?", (key,)).fetchone()

    def notices(self) -> list:
        with self.lock:
            return self.db.execute("SELECT a, b FROM notice ORDER BY k").fetchall()

    def lookup(self, key: bytes):
        with self.lock:
            return self.db.execute("SELECT body, serial, sig, cert FROM claim WHERE k=?", (key,)).fetchone()

    def close(self):
        self.db.close()

def credit_nullifier(cert: Certificate, out_index: int, P=None) -> bytes:
    if (P is None or P.fixes["output_index"]) and not out_index_ok(cert, out_index):
        raise Refused("credit output index is not an exact integer in range")
    return H("credit", cert.digest(), out_index)

def wire_nullifier(wire: dict) -> bytes:
    return H("wire", wire["rail"], wire["ext_id"])

def approve_msg(nul: bytes, item: bytes, consumer: str, consumer_head: bytes) -> bytes:
    return H("approve", nul, item, consumer, consumer_head)

def bls_rotating(roster) -> bool:

    return bool(getattr(roster, "key_rotation", False) and getattr(roster, "bls_rotation", False))

def consume_msg(nul: bytes, consumer: str, consumer_head: bytes, ke: int | None = None, rdig: bytes | None = None) -> bytes:

    if rdig is not None:
        return H("consume-rel", nul, consumer, consumer_head, ke, rdig)
    if ke is not None:
        return H("consume", nul, consumer, consumer_head, ke)
    return H("consume", nul, consumer, consumer_head)

def consume_at(P, msg: bytes, es) -> bytes:

    return at_epoch(msg, es) if getattr(P, "sign_epoch", False) else msg

def consume_epoch_ok(P, roster, e: int, es, fresh: bool = False, own=()) -> bool:

    if type(es) is not int:
        return False
    now = roster.current()
    crossed = sum(1 for h in own if type(h) is int and es < h <= now) if own else 0
    return e <= es <= now and (not fresh or now - es <= P.epoch_grace + crossed)

def use_slot_burns(P, roster, nul: bytes, consumer: str, consumer_head: bytes) -> set:

    book = getattr(roster, "strike_book", None)
    if not (getattr(P, "vouch_epoch", False) and getattr(P, "strike_vouch", False)) or book is None:
        return set()
    slot = strike_use_slot(nul, consumer)
    if book.paid.get(slot) != consumer_head:
        return set()
    return set(book.hard.get(slot, ()))

def carried_releases(P, fold) -> list:

    rl = fold.get("releases") if isinstance(fold, dict) else None
    if not P.release_carried or not isinstance(rl, list) or not rl:
        return []
    nb, sb = fold.get("release_body"), fold.get("spent_by")
    sbs = sb if (P.fixes["release_chain"] and isinstance(sb, list)) else [sb] * len(rl)
    out = []
    for i, x in enumerate(rl):
        nxt = rl[i + 1] if P.fixes["release_chain"] and i + 1 < len(rl) else None
        tgt = nxt["body"] if isinstance(nxt, dict) and isinstance(nxt.get("body"), dict) else nb
        si = sbs[i] if i < len(sbs) else None
        si = deser(canon(si)) if isinstance(si, dict) else si
        try:
            out.append(json.loads(canon({"rel": x, "body": tgt, "spent_by": _spent_by_entry(P, si)})))
        except Exception:
            out.append(None)
    return out

def carried_digest(entries) -> "bytes | None":

    return H("carried", canon(entries)) if entries else None

def consume_quorum_ok(P, roster, cert, nul: bytes, q, consumer: str, consumer_head: bytes, fresh: bool = False) -> str | None:

    if not q or not isinstance(q, dict):
        return "no consumption quorum"
    if not isinstance(q.get("signers"), list) or not all(isinstance(x, str) for x in q["signers"]) or \
            not isinstance(q.get("agg"), str):
        return "malformed consumption quorum"
    if q.get("consumer") != consumer or q.get("consumer_head") != consumer_head.hex():
        return "consumption quorum names another fold"
    signers = q.get("signers", [])
    if len(set(signers)) != len(signers):
        return "consumption quorum repeats a signer"
    if len(signers) < P.n:
        return f"consumption quorum has {len(signers)} signers of {P.n}"
    head = cert.spent_head()
    places = set(signer_places(P, roster, head))
    si = {}
    if getattr(P, "strike", False) and getattr(P, "strike_vouch", False) and \
            getattr(roster, "strike_book", None) is not None and any(s not in places for s in signers):

        held = places | set(verifier_places(P, roster, head))
        si = {y: (x, k) for x, (y, k) in fold_stand_ins(P, roster, strike_use_slot(nul, consumer), consumer_head,
                                                        places, held, True).items()}
        stood = [si[s][0] if s in si else s for s in signers]
        if len(set(stood)) != len(stood):
            return "consumption quorum names a place twice (the place and its replacement)"
    if any(s not in places and s not in si for s in signers):
        return "consumption quorum names a seat outside the pinned assignment"
    e = check_epoch(P, roster, head)
    ke = None
    if bls_rotating(roster):
        ke = q.get("epoch")
        if type(ke) is not int or not e <= ke <= roster.current():
            return "consumption quorum names no key epoch it may"
        if fresh and not roster.key_live(ke, roster.current(), P.epoch_grace):
            return "consumption quorum signed under keys past their two epochs"
        for s in signers:
            if s in si:
                continue
            k0, k1 = roster.epochs[e].get(s), roster.epochs[ke].get(s)
            if k0 is None or k1 is None or k0 not in roster.key_chain(s, k1):
                return "consumption quorum names a place that changed holder"
    keys = [si[s][1] if s in si else roster.bls_key(e if ke is None else ke, s) for s in signers]
    if any(k is None for k in keys):
        return "consumption quorum names a seat with no registered key"
    es = q.get("es") if getattr(P, "sign_epoch", False) else None
    if getattr(P, "sign_epoch", False) and not consume_epoch_ok(
            P, roster, e, es, fresh, use_slot_burns(P, roster, nul, consumer, consumer_head) if si else ()):
        return "consumption quorum names no epoch of signing it may (sign_epoch)"
    try:
        rdig = None
        if P.release_carried and "rel" in q:
            if not isinstance(q["rel"], list) or not q["rel"]:
                return "consumption quorum carries a malformed release"
            rdig = carried_digest(q["rel"])
        ok = bls.fast_aggregate_verify(keys, consume_at(P, consume_msg(nul, consumer, consumer_head, ke, rdig), es),
                                       bytes.fromhex(q["agg"]))
    except (ValueError, TypeError):
        ok = False
    if not ok:
        return "consumption aggregate fails; refused whole"
    return None

def abandon_msg(binding: bytes) -> bytes:
    return H("abandon", binding)

def rel_binding(P, rel) -> bytes | None:

    try:
        body = rel["body"]
        if not body_shape_ok(body):
            return None
        return fold_binding(P, body["old_head"], binding_digest(body))
    except (KeyError, TypeError, AttributeError, ValueError):
        return None

def abandonment_ok(P, roster, rel, consumer: str, binding: bytes, fresh=False) -> str | None:

    b = rel_binding(P, rel) if isinstance(rel, dict) else None
    if b is None:
        return "malformed abandonment certificate"
    head = rel["body"]["old_head"]
    if head["account"] != consumer or b != binding:
        return "the abandonment certificate names another transition"
    by_signers = P.fixes["abandon_by_signers"]
    need = P.n if by_signers else P.u
    try:
        ver = signer_places(P, roster, head) if by_signers else verifier_places(P, roster, head)
        e = check_epoch(P, roster, head)
        rot = getattr(roster, "key_rotation", False)
        ke = fate_key_epoch(P, roster, rel["body"])
        if rot and fresh and not roster.key_live(ke, roster.current(), P.epoch_grace):
            return "abandonment signed under keys past their two epochs"
        sigs = rel["sigs"] if isinstance(rel.get("sigs"), dict) else {}
        good = 0
        for seat, sig in sigs.items():
            if seat in ver and isinstance(sig, str):
                if rot and not same_holder(roster, seat, e, ke):
                    continue
                try:
                    roster.key(ke, seat).verify(abandon_msg(binding), bytes.fromhex(sig))
                    good += 1
                except (BadSignatureError, ValueError, AttributeError):
                    pass
    except (KeyError, TypeError, AttributeError, ValueError, Refused):
        return "malformed abandonment certificate"
    return None if good >= need else f"only {good} abandonments of the {need} needed"

def release_target_ok(P, roster, rel, new_body, nul: bytes, spent_by=None) -> bool:

    try:
        old, nh = rel["body"]["old_head"], new_body["old_head"]
        if not (head_shape_ok(old) and head_shape_ok(nh)) or old["account"] != nh["account"]:
            return False
        if rel_binding(P, {"body": new_body}) is None:
            return False
        if same_head(P, old, nh):
            return True
        if not P.fixes["release_spent_head"] or not isinstance(spent_by, Certificate):
            return False
        if nh["index"] <= old["index"] or not same_head(P, spent_by.spent_head(), old):
            return False
        if spent_by.digest() == body_digest(rel["body"]):
            return False
        if any(isinstance(d, dict) and d.get("nul") == nul.hex() for d in spent_by.body.get("folds", [])):
            return False
        if sigs_ok(P, roster, spent_by) or owner_auth_ok(P, spent_by) or \
                acceptance_ok(P, roster, spent_by, check_wires=False):
            return False
        return True
    except (KeyError, TypeError, AttributeError, ValueError, Refused):
        return False

def fate_conflict_signers(P, roster, cert: "Certificate", rel) -> list | None:

    b = rel_binding(P, rel) if isinstance(rel, dict) else None
    if b is None or b != fold_binding(P, cert.spent_head(), binding_digest(cert.body)):
        return None
    head = cert.spent_head()
    ver, e = set(verifier_places(P, roster, head)), check_epoch(P, roster, head)
    if getattr(roster, "key_rotation", False):
        try:
            e = key_epoch(P, roster, cert.body)
        except Refused:
            return None
    acc = cert.accept if isinstance(cert.accept, dict) else {}
    sigs = rel.get("sigs") if isinstance(rel.get("sigs"), dict) else {}
    out = []
    if P.fixes["abandon_by_signers"]:
        for seat in valid_signers(P, roster, cert):
            try:
                roster.key(e, seat).verify(abandon_msg(b), bytes.fromhex(sigs[seat]))
                out.append(seat)
            except (KeyError, BadSignatureError, ValueError, TypeError, AttributeError):
                pass
        return sorted(out)
    for seat in ver:
        k = roster.key(e, seat)
        try:
            k.verify(*acc_pair(P, roster, cert.body, cert.digest(), acc[seat]))
            k.verify(abandon_msg(b), bytes.fromhex(sigs[seat]))
            out.append(seat)
        except (KeyError, BadSignatureError, ValueError, TypeError, AttributeError):
            pass
    return sorted(out)

def quorum_canonical(q) -> bool:

    try:
        if not isinstance(q, dict) or not isinstance(q.get("consumer"), str):
            return False
        for f in ("consumer_head", "agg"):
            v = q.get(f)
            if not isinstance(v, str) or bytes.fromhex(v).hex() != v:
                return False
        if "epoch" in q and type(q["epoch"]) is not int:
            return False
        ss = q.get("signers")
        return isinstance(ss, list) and all(isinstance(x, str) for x in ss) and len(set(ss)) == len(ss)
    except Exception:
        return False

def consume_conflict_signers(P, roster, cert, out_index: int, qa, qb, defense=()):

    nul = credit_nullifier(cert, out_index, P)
    if P.release_carried:
        ds = [x for q in (qa, qb) if isinstance(q, dict) and isinstance(q.get("rel"), list) for x in q["rel"]]
        if P.fixes["abandonment"] and chain_excuses(P, roster, ds, nul, qa, qb):
            return None
    elif P.fixes["abandonment"]:
        ds = defense if isinstance(defense, (list, tuple)) else ()
        if P.fixes["defense_chain"] and P.fixes["defense_same_head"]:
            if chain_excuses(P, roster, ds, nul, qa, qb):
                return None
        else:
            for d in ds:
                if defense_ok(P, roster, d, nul, qa, qb):
                    return None
    if P.fixes["evidence_canonical"] and not (quorum_canonical(qa) and quorum_canonical(qb)):
        return None
    fa = (qa["consumer"], qa["consumer_head"])
    fb = (qb["consumer"], qb["consumer_head"])
    if fa == fb:
        return None
    for q in (qa, qb):
        if consume_quorum_ok(P, roster, cert, nul, q, q["consumer"], bytes.fromhex(q["consumer_head"])):
            return None
    return sorted(set(qa["signers"]) & set(qb["signers"]))

def defense_ok(P, roster, d, nul: bytes, qa, qb) -> bool:

    try:
        if not P.fixes["defense_same_head"]:
            rel = d.get("rel", d) if isinstance(d, dict) else d
            return any(abandonment_ok(P, roster, rel, q["consumer"], bytes.fromhex(q["consumer_head"])) is None
                       for q in (qa, qb))
        if not isinstance(d, dict) or not isinstance(d.get("rel"), dict) or not isinstance(d.get("body"), dict):
            return False
        for q, other in ((qa, qb), (qb, qa)):
            if abandonment_ok(P, roster, d["rel"], q["consumer"], bytes.fromhex(q["consumer_head"])) is not None:
                continue
            ob = rel_binding(P, {"body": d["body"]})
            if ob is None or ob.hex() != other["consumer_head"] or \
                    d["body"]["old_head"]["account"] != other["consumer"]:
                continue
            sb = d.get("spent_by")
            sb = deser(canon(sb)) if isinstance(sb, dict) else sb
            if release_target_ok(P, roster, d["rel"], d["body"], nul, sb):
                return True
        return False
    except (KeyError, TypeError, AttributeError, ValueError):
        return False

def release_edge(P, roster, d, nul: bytes):

    try:
        if not isinstance(d, dict) or not isinstance(d.get("rel"), dict) or not isinstance(d.get("body"), dict):
            return None
        rel, body = d["rel"], d["body"]
        a_acct, b_acct = rel["body"]["old_head"]["account"], body["old_head"]["account"]
        a_bind, b_bind = rel_binding(P, rel), rel_binding(P, {"body": body})
        if a_bind is None or b_bind is None or abandonment_ok(P, roster, rel, a_acct, a_bind) is not None:
            return None
        if P.fixes["defense_validated"] and not depth_ok(d, check_depth(P)):
            return None
        sb = d.get("spent_by")
        sb = deser(canon(sb)) if isinstance(sb, dict) else sb
        if not release_target_ok(P, roster, rel, body, nul, sb):
            return None
        return (a_acct, a_bind.hex()), (b_acct, b_bind.hex())
    except (KeyError, TypeError, AttributeError, ValueError):
        return None
    except Exception:
        if not P.fixes["defense_validated"]:
            raise
        return None

def _spent_by_entry(P, si):

    if not isinstance(si, Certificate):
        return None
    return json.loads(ser(si.light() if P.fixes.get("release_light") else si))

def chain_excuses(P, roster, defenses, nul: bytes, qa, qb) -> bool:

    adj = {}
    for d in defenses:
        e = release_edge(P, roster, d, nul)
        if e:
            adj.setdefault(e[0], set()).add(e[1])
    na, nb = (qa["consumer"], qa["consumer_head"]), (qb["consumer"], qb["consumer_head"])
    for src, dst in ((na, nb), (nb, na)):
        seen, todo = {src}, [src]
        while todo:
            x = todo.pop()
            for y in adj.get(x, ()):
                if y == dst:
                    return True
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
    return False

def _evidence_inbox(roster):

    with roster.lock:
        if getattr(roster, "evidence_inbox", None) is None:
            roster.evidence_inbox, roster.evidence_inflight = {}, set()
    return roster.evidence_inbox

def _entries_of_blob(blob) -> list:

    try:
        o = json.loads(blob)
    except (ValueError, TypeError):
        return []
    try:
        if isinstance(o, dict) and isinstance(o.get("path"), list):
            return [{"rel": e["rel"], "body": e["body"], "spent_by": e.get("spent_by")}
                    for e in o["path"] if isinstance(e, dict)]
        if isinstance(o, dict) and isinstance(o.get("release"), dict) and isinstance(o.get("body"), dict):
            return [{"rel": o["release"], "body": o["body"], "spent_by": o.get("spent_by")}]
    except (KeyError, TypeError):
        return []
    return []

def _defense_snapshot(P, x):

    try:
        if not isinstance(x, dict) or not nest_ok(x, check_depth(P)):
            return None
        dflt = lambda o: json.loads(ser(o)) if isinstance(o, Certificate) else None
        if P.fixes["defense_work_bounded"]:

            parts, n = [], 0
            for chunk in json.JSONEncoder(sort_keys=True, separators=(",", ":"), default=dflt).iterencode(x):
                n += len(chunk)
                if n > P.defense_entry_bytes:
                    return None
                parts.append(chunk)
            b = "".join(parts).encode()
        else:
            b = json.dumps(x, sort_keys=True, separators=(",", ":"), default=dflt).encode()
        if len(b) > P.defense_entry_bytes:
            return None
        return H("defense-entry", b).hex(), json.loads(b)
    except Exception:
        return None

def _record_reply(P, roster, key, seat, reply, deadline, at=None):

    inbox = _evidence_inbox(roster)
    if not isinstance(reply, list):
        return None
    bounded = P.fixes["defense_work_bounded"]
    if bounded:
        snaps = [_defense_snapshot(P, x) for x in reply[:P.defense_reply_cap]]
    with roster.burn_lock:
        now = roster.period_now(P) if at is None else at
        if deadline is not None and now >= deadline:
            return None
        box = inbox.setdefault(key, {"answered": set(), "entries": {}, "checked": {}, "count": {}})
        if deadline is not None:
            box["answered"].add(seat)
        if not bounded:
            snaps = [_defense_snapshot(P, x) for x in reply[:P.defense_reply_cap]]
        out = []
        for snap in snaps:
            if snap is None:
                continue
            dg, obj = snap
            out.append(obj)
            if dg in box["entries"]:
                continue
            if (deadline is not None or bounded) and box["count"].get(seat, 0) >= P.defense_reply_cap:
                continue
            box["entries"][dg] = obj
            box["count"][seat] = box["count"].get(seat, 0) + 1
        return out

def _record_supplied(P, roster, key, defense, admit=lambda: True):

    tok = None
    if P.fixes["supplied_registered_first"]:
        tok = object()
        with roster.burn_lock:
            roster.evidence_supplying.setdefault(key, {})[tok] = time.monotonic()
    try:
        if not admit():
            return []
        try:
            raw = list(itertools.islice(iter(defense), P.defense_reply_cap))
        except Exception:
            raw = []
        return _record_reply(P, roster, key, "supplied", raw, None)
    finally:
        if tok is not None:
            with roster.burn_lock:
                roster.evidence_supplying.get(key, {}).pop(tok, None)
                if P.fixes["evidence_before_storage"] and not roster.evidence_supplying.get(key, True):
                    del roster.evidence_supplying[key]

def _check_recorded(P, roster, key, nul, locked: bool):

    inbox = _evidence_inbox(roster)

    def todo():
        box = inbox.get(key)
        return [] if box is None else [(dg, o) for dg, o in box["entries"].items() if dg not in box["checked"]]
    if locked:
        for dg, o in todo():
            inbox[key]["checked"][dg] = release_edge(P, roster, o, nul) is not None
    else:
        with roster.burn_lock:
            work = todo()
        res = [(dg, release_edge(P, roster, o, nul) is not None) for dg, o in work]
        with roster.burn_lock:
            for dg, ok in res:
                inbox[key]["checked"].setdefault(dg, ok)
    box = inbox.get(key)
    if box is None:
        return []
    return [o for dg, o in box["entries"].items() if box["checked"].get(dg)]

def _defense_holder(P, roster, net, seat, epoch):

    c = net.checkers.get(seat)
    if c is None or not P.fixes["defense_by_tenure"] or epoch is None:
        return c
    vk = roster.epochs[epoch].get(seat) if 0 <= epoch < len(roster.epochs) else None
    if vk is None or not hasattr(c, "vk") or _held_by(c, vk):
        return c
    return next((x for x in getattr(net, "tenures", {}).get(seat, ()) if _held_by(x, vk)), None)

def _held_by(c, vk_hex: str) -> bool:

    h = getattr(c, "_holds", None)
    return h(bytes.fromhex(vk_hex)) if h is not None else c.vk.hex() == vk_hex

def _poll_defenses(P, roster, net, key, nul, seats, deadlines, wait=True, epoch=None):

    _evidence_inbox(roster)
    inflight = roster.evidence_inflight
    retry = P.fixes["poll_retry"]
    started = roster.evidence_inflight_t
    waits = []
    for s in seats:
        c = _defense_holder(P, roster, net, s, epoch)
        if c is None:
            continue
        tok = object()
        with roster.burn_lock:
            if (key, s) in inflight:
                st = started.get((key, s))
                if not (retry and st is not None and time.monotonic() - st[1] >= P.call_timeout):
                    continue
            inflight.add((key, s))
            started[(key, s)] = (tok, time.monotonic())

        def poll(_, c=c, s=s, tok=tok):
            stamped = False
            mark = (s, tok) if P.fixes["receipt_by_poll"] else (s, None)
            try:
                try:
                    d = c.defenses(nul)
                except BaseException:
                    d = None
                at = None
                if P.fixes["receipt_stamp_at_return"] and isinstance(d, list):
                    with roster.lock:
                        at = roster.period_now(P)
                        roster.evidence_returned.setdefault(key, {})[mark] = (at, time.monotonic())
                        stamped = True
                _record_reply(P, roster, key, s, d, deadlines[s], at)
            except Exception:
                pass
            finally:
                if stamped:
                    with roster.lock:
                        roster.evidence_returned.get(key, {}).pop(mark, None)
                with roster.burn_lock:
                    st = started.get((key, s))
                    if not retry or st is None or st[0] is tok:
                        inflight.discard((key, s))
                        started.pop((key, s), None)
        if P.fixes["burn_poll_deadline"]:
            waits.append(_call_thread(poll, s))
        else:
            poll(None)
    if not wait:
        return
    end = time.monotonic() + P.call_timeout
    for f in waits:
        f.wait(max(0.0, end - time.monotonic()))

def _schedule_repoll(P, roster, net, key, nul, ask, deadlines, epoch=None):

    live = P.fixes["repoll_every_name"]
    with roster.lock:
        if live:
            for x in ask:
                roster.repoll_due.setdefault(key, {}).setdefault(x, deadlines[x])
        if key in roster.repoll_keys:
            return
        roster.repoll_keys.add(key)

    def hook(e):
        with roster.burn_lock:
            box = roster.evidence_inbox.get(key)
            answered = set(box["answered"]) if box else set()
            res = getattr(roster, "evidence_resolved", {}).get(key)
        now = roster.period_now(P)
        with roster.lock:
            due = dict(roster.repoll_due.get(key, {})) if live else {x: deadlines[x] for x in ask}
            gone = set(res["burned"]) if live and res and not res["excused"] else set()
            todo = [x for x, d in due.items() if x not in answered and x not in gone and now < d]
            if (res and (res["excused"] or not live)) or not todo:
                roster.repoll_keys.discard(key)
                roster.repoll_due.pop(key, None)
                return False
        _poll_defenses(P, roster, net, key, nul, todo, due, wait=False, epoch=epoch)
        return True
    with roster.lock:
        roster.epoch_hooks.append(hook)

def consume_burn(P, roster, net, cert, out_index: int, qa, qb, defense=(), first_seen=None, _between=None) -> dict:

    F = P.fixes
    try:
        tenure = check_epoch(P, roster, cert.spent_head())
    except Refused:
        return {"burned": 0, "named": [], "excused": True}
    if not F["defense_procedure"] or P.release_carried:
        named = consume_conflict_signers(P, roster, cert, out_index, qa, qb, defense)
        if named is None:
            return {"burned": 0, "named": [], "excused": True}
        r = burn(roster, named, epoch=tenure)
        return {"burned": r["burned"], "named": named, "excused": False}
    nul = credit_nullifier(cert, out_index, P)
    R = F["burn_receipt_rule"]
    if R:
        key = H("evidence", nul, *sorted([qa["consumer_head"], qb["consumer_head"]])).hex()
        if defense:
            if F["supplied_registered_first"]:
                admit = (lambda: consume_conflict_signers(P, roster, cert, out_index, qa, qb, ()) is not None) \
                    if F["evidence_before_storage"] else (lambda: True)
                defense = _record_supplied(P, roster, key, defense, admit) or []
            else:
                defense = _record_reply(P, roster, key, "supplied", list(defense)[:P.defense_reply_cap], None) or []
    if F["defense_validated"]:
        defense = [x for x in (defense or ()) if release_edge(P, roster, x, nul) is not None]
    key = H("evidence", nul, *sorted([qa["consumer_head"], qb["consumer_head"]])).hex()
    with roster.lock:
        if getattr(roster, "evidence_resolved", None) is None:
            roster.evidence_resolved = {}
        if getattr(roster, "evidence_seen", None) is None:
            roster.evidence_seen = {}
    kept, seen = roster.evidence_resolved, roster.evidence_seen
    if F["burn_defense_any_route"]:
        named = consume_conflict_signers(P, roster, cert, out_index, qa, qb, ())
        if named is None:
            return {"burned": 0, "named": [], "excused": True}
        if defense and consume_conflict_signers(P, roster, cert, out_index, qa, qb, list(defense)) is None:
            with roster.burn_lock:
                if F["burn_fresh_seats_defended"] or not (key in kept and not kept[key]["excused"]):

                    kept[key] = {"excused": True, "defense": list(defense),
                                 "burned": kept.get(key, {}).get("burned", [])}
                    return {"burned": 0, "named": named, "excused": True}
    else:
        named = consume_conflict_signers(P, roster, cert, out_index, qa, qb, defense)
        if named is None:
            return {"burned": 0, "named": [], "excused": True}

    def settled():
        if not (F["burn_resolution_kept"] and key in kept):
            return None
        k = kept[key]
        if k["excused"]:
            return {"burned": 0, "named": named, "excused": True, "kept": True}
        if F["burn_names_each_pair"]:
            fresh = [x for x in named if not is_burned(roster, x, tenure)]
            if fresh and F["burn_fresh_seats_defended"]:
                return None
            r = burn(roster, fresh, epoch=tenure) if fresh else {"burned": 0}
            k["burned"] = sorted(set(k["burned"]) | set(named))
            return {"burned": r["burned"], "named": named, "excused": False, "kept": True}
        return {"burned": 0, "named": named, "excused": False, "kept": True}

    with (roster.burn_lock if F["burn_decided_once"] else _NoLock()):
        done = settled()
    if done is not None:
        return done
    if F["burn_fresh_seats_defended"] and key in kept and not kept[key]["excused"]:
        ask = [x for x in named if not is_burned(roster, x, tenure)]
        tkey = H("evidence-pair", key, *sorted(ask)).hex()
    else:
        ask, tkey = named, key
    with roster.lock:
        if getattr(roster, "evidence_received", None) is None:
            roster.evidence_received = {}
    received = roster.evidence_received
    with roster.lock:
        if getattr(roster, "evidence_pending", None) is None:
            roster.evidence_pending = {}
    pending = roster.evidence_pending
    if F["burn_timer_own_clock"] or first_seen is None:
        start = roster.period_now(P)
    else:
        start = first_seen
    if F["burn_period_per_seat"]:
        with roster.burn_lock:
            seat_start = {x: (seen.setdefault(H("seat-named", key, x).hex(), start) if F["burn_timer_durable"]
                              else start) for x in ask}
    if R:
        return _burn_by_receipt(P, roster, net, cert, out_index, qa, qb, defense, nul, key, named, ask, tkey, start,
                                seat_start if F["burn_period_per_seat"] else None, seen, kept, settled, _between)
    found, missing = [], []
    for s in ask:
        c = net.checkers.get(s)
        try:
            if c is None:
                raise Silent(s)
            d = timed_call(P, lambda c=c: c.defenses(nul), s) if F["burn_poll_deadline"] else c.defenses(nul)
            if not isinstance(d, list):
                raise Silent(s)
            got = [x for x in d if isinstance(x, dict)]
            hold = F["burn_pending_counts"] and bool(got)
            if hold:
                with roster.burn_lock:
                    pending[key] = pending.get(key, 0) + 1
            try:
                if F["defense_validated"]:
                    got = [x for x in got if release_edge(P, roster, x, nul) is not None]
                found += got
                if F["burn_defense_on_receipt"] and got:
                    with roster.burn_lock:
                        received.setdefault(key, []).extend(got)
            finally:
                if hold:
                    with roster.burn_lock:
                        pending[key] -= 1
        except Exception:
            missing.append(s)
    if _between is not None:
        _between()
    lock = roster.burn_lock if F["burn_decided_once"] else _NoLock()
    with lock:
        if F["burn_defense_on_receipt"]:
            found = found + [x for x in received.get(key, []) if x not in found]
        if F["defense_validated"]:
            found = [x for x in found if release_edge(P, roster, x, nul) is not None]
        if found and consume_conflict_signers(P, roster, cert, out_index, qa, qb, list(defense or ()) + found) is None:
            prev = kept.get(key, {})
            kept[key] = {"excused": True, "defense": found, "burned": prev.get("burned", [])}
            return {"burned": 0, "named": named, "excused": True}
        if F["burn_decided_once"]:
            done = settled()
            if done is not None:
                return done
        if F["burn_pending_counts"] and pending.get(key, 0) > 0:

            return {"burned": 0, "named": named, "excused": False, "deferred": True, "missing": missing,
                    "pending": pending[key]}

        if F["burn_period_per_seat"]:
            waiting = [x for x in missing if roster.period_now(P) < seat_start[x] + P.defense_period]
            if F["burn_defers"] and waiting:
                return {"burned": 0, "named": named, "excused": False, "deferred": True, "missing": missing}
        else:
            if F["burn_timer_durable"]:
                start = seen.setdefault(tkey, start)
            if F["burn_defers"] and missing and roster.period_now(P) < start + P.defense_period:
                return {"burned": 0, "named": named, "excused": False, "deferred": True, "missing": missing}
        r = burn(roster, ask, epoch=tenure)
        prev = kept.get(key, {}).get("burned", [])
        kept[key] = {"excused": False, "burned": sorted(set(prev) | set(ask))}
        return {"burned": r["burned"], "named": named, "excused": False}

def _burn_by_receipt(P, roster, net, cert, out_index, qa, qb, defense, nul, key, named, ask, tkey, start, seat_start,
                     seen, kept, settled, _between):

    F = P.fixes
    if seat_start is not None:
        deadlines = {x: seat_start[x] + P.defense_period for x in ask}
    else:
        with roster.burn_lock:
            base = seen.setdefault(tkey, start) if F["burn_timer_durable"] else start
        deadlines = {x: base + P.defense_period for x in ask}
    tenure = check_epoch(P, roster, cert.spent_head())
    _poll_defenses(P, roster, net, key, nul, ask, deadlines, epoch=tenure)
    if _between is not None:
        _between()
    _check_recorded(P, roster, key, nul, locked=False)
    with roster.burn_lock:
        found = _check_recorded(P, roster, key, nul, locked=True)
        if found and consume_conflict_signers(P, roster, cert, out_index, qa, qb, list(defense or ()) + found) is None:
            prev = kept.get(key, {})
            kept[key] = {"excused": True, "defense": found, "burned": prev.get("burned", [])}
            return {"burned": 0, "named": named, "excused": True}
        done = settled()
        if done is not None:
            return done
        box = roster.evidence_inbox.get(key, {"answered": set()})
        missing = [x for x in ask if x not in box["answered"]]
        if F["receipt_stamp_at_return"]:
            with roster.lock:
                now = roster.period_now(P)
                t = time.monotonic()

                ret = {}
                for (x, _), (e, w) in roster.evidence_returned.get(key, {}).items():
                    if t - w < P.call_timeout:
                        ret[x] = min(e, ret.get(x, e))
            waiting = [x for x in missing if now < deadlines[x] or (x in ret and ret[x] < deadlines[x])]
        else:
            waiting = [x for x in missing if roster.period_now(P) < deadlines[x]]
        if F["burn_defers"] and waiting:
            if F["poll_retry"]:
                _schedule_repoll(P, roster, net, key, nul, ask, deadlines, epoch=tenure)
            return {"burned": 0, "named": named, "excused": False, "deferred": True, "missing": missing}
        if F["supplied_registered_first"]:
            t = time.monotonic()
            live = [w for w in roster.evidence_supplying.get(key, {}).values() if t - w < P.call_timeout]
            if live:
                return {"burned": 0, "named": named, "excused": False, "deferred": True, "missing": missing,
                        "supplying": len(live)}
        r = burn(roster, ask, epoch=tenure)
        prev = kept.get(key, {}).get("burned", [])
        kept[key] = {"excused": False, "burned": sorted(set(prev) | set(ask))}
        return {"burned": r["burned"], "named": named, "excused": False}

class _NoLock:
    def __enter__(self):
        return self

    def __exit__(self, *a):
        return False

def opened_credit(P, fold, o) -> bool:

    return bool(P is not None and getattr(P, "hidden_tiers", False) and isinstance(o, dict) and "c" in o and
                isinstance(fold, dict) and isinstance(fold.get("opening"), dict))

def credit_value(P, fold, o):

    if not opened_credit(P, fold, o):
        return output_value(P, o)
    op = fold["opening"]
    if set(op) != {"v", "r"} or type(op["v"]) is not int or type(op["r"]) is not str or \
            not 0 < op["v"] < 2 ** 63 or not hidden.disclose_ok(o, op["v"], op["r"]):
        raise Refused("the credit's opening does not open its commitment")
    return op["v"]

def fold_descriptor(fold, P=None) -> dict:

    if fold["kind"] == "wire":
        return {"kind": "wire", "nul": wire_nullifier(fold["wire"]).hex(), "amount": fold["wire"]["amount"]}
    c = fold["cert_obj"]
    o = c.body["outputs"][fold["out"]]
    if opened_credit(P, fold, o):
        return {"kind": "credit", "nul": credit_nullifier(c, fold["out"], P).hex(), "amount": fold["opening"]["v"],
                "r": fold["opening"]["r"]}
    if P is not None and (("c" in o) if getattr(P, "hidden_tiers", False) else P.hidden_amounts):
        return {"kind": "credit", "nul": credit_nullifier(c, fold["out"], P).hex(), "c": o["c"]}
    return {"kind": "credit", "nul": credit_nullifier(c, fold["out"], P).hex(), "amount": o["amount"]}

def addressed_to(P, o, consumer: str, fold) -> bool:

    if (isinstance(o, dict) and "tag" in o) if getattr(P, "hidden_tiers", False) else P.hidden_amounts:
        return isinstance(o, dict) and "tag" in o and isinstance(fold, dict) and \
            type(fold.get("claim")) is str and hidden.claim_ok(o, consumer, fold["claim"])
    return isinstance(o, dict) and o.get("payee") == consumer

def output_value(P, o):

    return o["c"] if (("c" in o) if getattr(P, "hidden_tiers", False) else P.hidden_amounts) else o["amount"]

def binding_digest(body: dict) -> bytes:

    return H("binding", canon(body))

def fold_binding(P, consumer_head_obj: dict, consuming_body_digest: bytes) -> bytes:

    return consuming_body_digest if P.fixes["fold_body_binding"] else head_digest(consumer_head_obj)

def approval_target(P, roster, fold, consumer: str, binding: bytes):

    if fold["kind"] == "wire":
        w = fold["wire"]
        return approve_msg(wire_nullifier(w), H("wire-item", canon(w)), consumer, binding), w["epoch"]
    cert = fold["cert_obj"]
    return approve_msg(credit_nullifier(cert, fold["out"], P), cert.digest(), consumer, binding), \
        key_epoch(P, roster, cert.body)

def check_fold(P, roster, fold, consumer: str, consumer_head_obj: dict, consuming_body_digest: bytes = b"", at=None,
               gf=None):

    now = roster.current() if at is None or not P.fixes["fold_time_deadline"] else at
    consumer_head = fold_binding(P, consumer_head_obj, consuming_body_digest)
    if fold["kind"] == "wire":
        w = fold["wire"]
        nul = wire_nullifier(w)
        if w["payee"] != consumer:
            return "wire not addressed to this account", 0, nul
        if P.fixes["currency_match"] and wire_currency(w) != head_currency(roster, consumer_head_obj):
            return f"wire in {wire_currency(w)} into an account held in {head_currency(roster, consumer_head_obj)}", 0, nul
        prior = roster.wire_consumed.get(nul.hex())
        recorded = P.fixes["wire_recorded_stays"] and P.fixes["wire_once"] and prior == consumer_head.hex()
        why = consortium_check(roster, w, fold["quorum"], recorded)
        if why:
            return why, 0, nul
        if P.fixes["wire_once"] and prior is not None and prior != consumer_head.hex():
            return "wire already consumed by another transition", 0, nul
        if getattr(P, "wire_gf_all", False) and P.stage1_floor is not None and gf is not False:
            if gf is None:
                return "this signer cannot check the wire record's Guy Fawkes signatures", 0, nul
            both = gf(w)
            why = consortium_check(roster, w, {s: x for s, x in fold["quorum"].items() if s in both}, recorded)
            if why:
                return "with both signatures checked at this signer, the " + why, 0, nul
        ver, item, epoch = wire_verifier_places(P, roster, w, recorded), H("wire-item", canon(w)), w["epoch"]
    else:
        cert = fold["cert_obj"]
        try:
            nul = credit_nullifier(cert, fold["out"], P)
        except Refused as x:
            return x.why, 0, b""
        if getattr(P, "ring_settle", False) and getattr(P, "ring_fold_guard", False):
            wid = getattr(roster, "ring_bodies", {}).get(cert.digest().hex())
            if wid is not None and ringmod.ring_nul(wid, fold["out"]) in roster.ring_consumed:
                return "a ring credit is consumed with its ring and folds nowhere else", 0, nul
        from_ring = ring_origin(P, fold)
        if from_ring:
            why = ring_origin_ok(P, roster, fold)
            if why:
                return why, 0, nul
        o = cert.body["outputs"][fold["out"]]
        if not addressed_to(P, o, consumer, fold):
            return "credit not addressed to this account", 0, nul
        if getattr(P, "seed_table", False) and not getattr(P, "slot_late", False):
            why = seed_slot_record(P, roster, cert)
            if why:
                return why, 0, nul
        if P.fixes["currency_match"] and head_currency(roster, cert.spent_head()) != head_currency(roster, consumer_head_obj):
            return (f"credit in {head_currency(roster, cert.spent_head())} into an account held in "
                    f"{head_currency(roster, consumer_head_obj)}"), 0, nul
        if P.fixes["depth_one_rule"] and not nest_ok(fold, P.fold_depth):
            return f"fold nests deeper than {P.fold_depth} levels", 0, nul
        if P.fixes["epoch_current"] and cert.body["new_head"]["epoch"] > now:
            return "credit dated in a future epoch", 0, nul
        if P.fixes["deadline"] and not getattr(P, "late_fold", False) and \
                roster.age(cert.body["new_head"]["epoch"], now, P.fixes["windows_in_time"]) > P.fold_window:
            return "credit past its acceptance deadline", 0, nul
        if at is None and not due_open(P, roster, cert.body):
            return "credit past the third band's due time", 0, nul
        why = credit_life_ok(P, roster, cert.spent_head()["beacon"], cert.body["new_head"]["epoch"])
        if why:
            return why, 0, nul
        why = None if from_ring else acceptance_ok(P, roster, cert.prev)
        if why:
            return "the credit's paying head was never accepted: " + why, 0, nul
        if P.fixes["credit_own_acceptance"] and not from_ring:
            why = acceptance_ok(P, roster, cert, check_wires=False)
            if why:
                return "the credit's own paying transition was never accepted: " + why, 0, nul
        if P.fixes["credit_wire_gate"] and not from_ring:
            why = wires_recorded(P, roster, cert)
            if why:
                return why, 0, nul
        if P.fixes["consume_quorum"]:
            why = consume_quorum_ok(P, roster, cert, nul, fold.get("consume"), consumer, consumer_head, fresh=at is None)
            if why:
                return why, 0, nul
        if not P.fixes["verifier_evidence_required"]:
            if len(cert.sigs) >= P.n and getattr(P, "slot_late", False) and getattr(P, "seed_table", False):
                why = seed_slot_record(P, roster, cert)
                if why:
                    return why, 0, nul
            try:
                val = credit_value(P, fold, o)
            except Refused as e:
                return e.why, 0, nul
            return (None if len(cert.sigs) >= P.n else "too few signatures"), val, nul
        why = None if from_ring else sigs_ok(P, roster, cert)
        if why:
            return "credit certificate: " + why, 0, nul
        payer_head = cert.spent_head() if P.fixes["verifiers_from_payer_head"] else consumer_head_obj
        ver = verifier_places(P, roster, payer_head)
        item, epoch = cert.digest(), (key_epoch(P, roster, cert.body) if P.fixes["verifiers_from_payer_head"]
                                      else check_epoch(P, roster, payer_head))
    msg = approve_msg(nul, item, consumer, consumer_head)
    checks = Checks()
    approvals = fold.get("approvals")
    si = {}
    if fold["kind"] == "wire" and getattr(P, "strike", False) and getattr(P, "strike_verifier", False) and \
            getattr(P, "strike_wire", False) and getattr(roster, "strike_book", None) is not None:

        si = {y: (x, k) for x, (y, k) in fold_stand_ins(P, roster, strike_wire_slot(nul), consumer_head, set(ver),
                                                        set(ver), False).items()}
    for a in (approvals if isinstance(approvals, list) else []):
        if si and isinstance(a, dict) and a.get("seat") in si and isinstance(a.get("sig"), str):
            x, vk = si[a["seat"]]
            try:
                checks.add(x, vk, msg, bytes.fromhex(a["sig"]))
            except (BadSignatureError, AttributeError, ValueError, TypeError):
                pass
            continue
        if isinstance(a, dict) and isinstance(a.get("seat"), str) and a["seat"] in ver and isinstance(a.get("sig"), str):
            vk = roster.key(epoch, a["seat"])
            try:
                if vk is not None:
                    checks.add(a["seat"], vk, msg, bytes.fromhex(a["sig"]))
            except (BadSignatureError, AttributeError, ValueError, TypeError):
                pass
    ok = set(checks.valid())
    if len(ok) < P.u:
        return f"only {len(ok)} verifier approvals of the {P.u} needed from {len(ver)}", 0, nul
    if fold["kind"] != "wire" and getattr(P, "slot_late", False) and getattr(P, "seed_table", False):
        why = seed_slot_record(P, roster, cert)
        if why:
            return why, 0, nul
    if fold["kind"] == "wire":
        return None, fold["wire"]["amount"], nul
    try:
        return None, credit_value(P, fold, o), nul
    except Refused as e:
        return e.why, 0, nul

def wire_msg(wire: dict) -> bytes:
    return H("wire-record", canon(wire))

def consortium_check(roster, wire: dict, quorum: dict, recorded=False) -> str | None:

    if not wire_epoch_ok(roster, wire, recorded):
        return "wire names an epoch that does not exist"
    cells = getattr(roster, "cells", None)
    if cells is not None:
        return cells.wire_check(wire, quorum, wire_msg(wire))
    if getattr(roster, "wire_jury", None):
        from . import wirejury
        return wirejury.jury_check(roster, wire, quorum)
    e = wire["epoch"]
    stake = roster.epoch_stake[e] if e < len(roster.epoch_stake) else {}
    total = sum(stake.get(s, 0) for s in roster.epochs[e])
    got = 0
    for seat, sig in quorum.items():
        vk = roster.key(e, seat)
        if vk is None:
            continue
        try:
            vk.verify(wire_msg(wire), bytes.fromhex(sig))
            got += stake.get(seat, 0)
        except BadSignatureError:
            pass
    return None if 3 * got > 2 * total else "wire lacks a two-thirds stake-weighted quorum"

def conflict_signers(P, roster, a: Certificate, b: Certificate, defense=()):

    ha, hb = a.body["old_head"], b.body["old_head"]
    if (ha["account"], ha["index"]) != (hb["account"], hb["index"]) or a.digest() == b.digest():
        return None
    if getattr(P, "seed_resign", False) and seed_same_content(a, b):

        return None
    if P.fixes["evidence_filter"] and not same_head(P, ha, hb):
        return None
    if P.fixes["two_signatures_confess"] and P.fixes["evidence_filter"]:

        return sorted(set(valid_signers(P, roster, a)) & set(valid_signers(P, roster, b)))
    if sigs_ok(P, roster, a) or sigs_ok(P, roster, b):
        return None
    if P.fixes["evidence_filter"]:
        return sorted(set(valid_signers(P, roster, a)) & set(valid_signers(P, roster, b)))
    return sorted(set(a.sigs) & set(b.sigs))

def seed_slot_record(P, roster, cert: "Certificate") -> "str | None":

    h = cert.spent_head()
    key = (h.get("account"), h.get("index"))
    with roster.burn_lock:
        book = roster.__dict__.setdefault("seed_slots", {})
        first = book.get(key)
        if isinstance(first, dict):
            d = body_digest(cert.body)
            if first["bound"] is not None and d != first["bound"]:
                t = cert.body.get("stall_table", 0) if isinstance(cert.body, dict) else 0
                tr = first.get("trans", {}).get(t + 1)
                if tr is None and "trans" not in first and first.get("redraw") == t + 1:
                    tr = {"stmts": first.get("stmts", {}), "stmt_epoch": first.get("stmt_epoch")}
                st = tr["stmts"] if tr else {}
                liars = sorted(x for x in valid_signers(P, roster, cert) if x in st and st[x][0] != d)
                if liars:
                    conflicts = roster.__dict__.setdefault("seed_conflicts", {})
                    if key not in conflicts:
                        conflicts[key] = {"named": liars, "epoch": tr.get("stmt_epoch") or key_epoch(P, roster, cert.body),
                                          "evidence": ({x: st[x] for x in liars}, ser(cert.light())),
                                          "burned": False, "kind": "stall statement", "table": t}
                return "seed_table: this slot was redrawn after a stall; only its bound body folds" + \
                    (f"; {len(liars)} seats named for statements against their signatures" if liars else "")
            if first["cert"] is None:
                first["cert"], first["bound"] = cert.light(), d
            return None
        if first is None:
            book[key] = cert.light()
            return None
        if first.digest() == cert.digest():
            return None
        if getattr(P, "seed_resign", False) and seed_content(first.body) == seed_content(cert.body):
            return "seed_table: this slot's payment is already folded (the same content signed in another round)"
        if getattr(P, "fund_payouts", False) and getattr(P, "withdrawal_fund", False):
            roster.__dict__.setdefault("seed_refused", {}).setdefault(cert.digest().hex(), roster.current())
        conflicts = roster.__dict__.setdefault("seed_conflicts", {})
        if key not in conflicts:
            named = set(conflict_signers(P, roster, first, cert) or []) | \
                set(accept_conflict_signers(P, roster, first, cert) or [])
            conflicts[key] = {"named": sorted(named), "epoch": key_epoch(P, roster, first.body),
                              "evidence": (ser(first), ser(cert.light())), "burned": False}
        return f"seed_table: a second body for this slot (double spend); {len(conflicts[key]['named'])} seats named"

def accept_conflict_signers(P, roster, a: Certificate, b: Certificate) -> list | None:

    ha, hb = a.body["old_head"], b.body["old_head"]
    if not same_head(P, ha, hb) or a.digest() == b.digest():
        return None
    e, out = check_epoch(P, roster, ha), []
    for seat in verifier_places(P, roster, ha):
        try:
            for c in (a, b):
                roster.key(key_epoch(P, roster, c.body), seat).verify(*acc_pair(P, roster, c.body, c.digest(), c.accept[seat]))
            out.append(seat)
        except (BadSignatureError, ValueError, TypeError, KeyError, AttributeError):
            pass
    return sorted(out)

def present_double(P, roster, first, cert, finder=None) -> "dict | None":

    if not getattr(P, "double_sign_burn", False) or first is None or cert is None:
        return None
    try:
        a = first if isinstance(first, Certificate) else deser(first)
        hb = cert.spent_head()
        key = (hb["account"], hb["index"])
    except Exception:
        return None
    with roster.burn_lock:
        book = roster.__dict__.setdefault("double_burns", {})
        if key in book:
            return book[key]
        try:
            named = set(conflict_signers(P, roster, a, cert) or []) | set(accept_conflict_signers(P, roster, a, cert) or [])
        except (Refused, KeyError, TypeError, ValueError, AttributeError):
            return None
        if not named:
            return None
        r = burn(roster, sorted(named), 0, key_epoch(P, roster, a.body))
        book[key] = {"named": sorted(named), "burn": r, "finder": finder, "epoch": key_epoch(P, roster, a.body),
                     "evidence": (ser(a), ser(cert.light()))}
        return book[key]

def vouch_key(head: dict) -> bytes:

    return H("vouched", head["account"], head["index"], head["epoch"], head["beacon"])

def vouch_proof(P, roster, cert: Certificate) -> str | None:

    head = cert.spent_head()
    e, acc, checks = key_epoch(P, roster, cert.body), cert.accept if isinstance(cert.accept, dict) else {}, Checks()
    for seat in verifier_places(P, roster, head):
        try:
            checks.add(seat, roster.key(e, seat), *acc_pair(P, roster, cert.body, cert.digest(), acc[seat]))
        except (BadSignatureError, ValueError, TypeError, KeyError, AttributeError):
            pass
    good = len(checks.valid())
    if good < P.u:
        return f"only {good} acceptances of the {P.u} needed from {P.v} verifiers"
    binding = fold_binding(P, head, binding_digest(cert.body)).hex()
    for d in cert.body["folds"]:
        if d["kind"] == "wire" and roster.wire_consumed.get(d["nul"]) != binding:
            return "a wire in it is not recorded for it"
    return None

def evidence_cert(P, roster, cert: Certificate, own=None) -> Certificate:

    head, sigs = cert.spent_head(), dict(cert.sigs if isinstance(cert.sigs, dict) else {})
    one = lambda t: bytes.fromhex(t).hex()
    if own is not None:
        sigs[own[0]] = {"serial": own[1], "sig": own[2].hex()}
    c = Certificate(cert.body, sigs, [], None, None, None,
                    {"vk": one(cert.owner["vk"]), "sig": one(cert.owner["sig"]), **({"ots": True} if cert.owner.get("ots") else {})})
    c.sigs = {s: {"serial": sigs[s]["serial"], "sig": one(sigs[s]["sig"])} for s in valid_signers(P, roster, c)}
    e, acc, checks = key_epoch(P, roster, cert.body), cert.accept if isinstance(cert.accept, dict) else {}, Checks()
    for seat in verifier_places(P, roster, head):
        try:
            checks.add(seat, roster.key(e, seat), *acc_pair(P, roster, c.body, c.digest(), acc[seat]))
        except (BadSignatureError, ValueError, TypeError, KeyError, AttributeError):
            pass
    c.accept = {s: one(acc[s]) for s in checks.valid()}
    return c

def read_notice(P, roster, a: bytes, b: bytes) -> list | None:

    try:
        if not (blob_depth_ok(a, check_depth(P)) and blob_depth_ok(b, check_depth(P))):
            return None
        ca, cb = deser(a), deser(b)
        if ca.digest() == cb.digest() or not same_head(P, ca.body["old_head"], cb.body["old_head"]) or \
                owner_auth_ok(P, ca) is not None or owner_auth_ok(P, cb) is not None:
            return None
        return sorted(set(conflict_signers(P, roster, ca, cb) or []) | set(accept_conflict_signers(P, roster, ca, cb) or []))
    except Exception:
        return None

def refusal_cert(ev) -> Certificate | None:

    try:
        d, serial, sig, blob, who = ev
        c = deser(blob)
        if c is None or c.digest() != d:
            return None
        return Certificate(c.body, dict(c.sigs or {}, **{who: {"serial": serial, "sig": sig.hex()}}), c.skips or [],
                           None, None, c.accept, c.owner, c.releases)
    except Exception:
        return None

def false_proof_signers(P, roster, cert: Certificate):

    if P.fixes["evidence_decoded"]:

        try:
            cert = deser(ser(cert))
        except Exception:
            return None
    if sigs_ok(P, roster, cert):
        return None
    folds = cert.body.get("folds")
    if not isinstance(folds, list) or not all(isinstance(d, dict) for d in folds):
        return valid_vouchers(P, roster, cert) if P.vouch_k else \
            valid_signers(P, roster, cert) if P.fixes["evidence_filter"] else sorted(cert.sigs)
    values = [d.get("c") if is_hidden(cert.body) and d.get("kind") == "credit" else d.get("amount") for d in folds]
    nuls = [d.get("nul") for d in folds]
    if not all(isinstance(x, str) for x in nuls):
        return valid_vouchers(P, roster, cert) if P.vouch_k else \
            valid_signers(P, roster, cert) if P.fixes["evidence_filter"] else sorted(cert.sigs)
    bad_shape = P.fixes["verifier_recheck_folds"] and (len(set(nuls)) != len(nuls) or len(nuls) > P.max_fold)
    if not bad_shape and not Proof.check(P, cert.body, values, roster):
        return None
    if P.vouch_k:
        return valid_vouchers(P, roster, cert)
    return valid_signers(P, roster, cert) if P.fixes["evidence_filter"] else sorted(cert.sigs)

def past_holder(roster, seat, epoch):

    if not roster.burn_by_tenure or epoch is None or not 0 <= epoch < len(roster.epochs):
        return None
    k = roster.epochs[epoch].get(seat)
    if k is None:
        return None
    cur = roster.bond_key.get(seat)
    if not getattr(roster, "key_rotation", False):
        return (seat, k) if cur != k else None

    if cur is not None and k in roster.key_chain(seat, cur):
        return None
    for (s, was) in list(roster.past_bonds):
        if s == seat and k in roster.key_chain(seat, was):
            return (seat, was)
    return (seat, k)

def is_burned(roster, seat, epoch=None) -> bool:

    was = past_holder(roster, seat, epoch)
    return was in roster.burned_bonds if was else seat in roster.tombstoned

def burn(roster, seats, victim_loss: int = 0, epoch=None) -> dict:

    if epoch is not None and not (type(epoch) is int and 0 <= epoch < len(roster.epochs)):
        raise Refused("a burn for an epoch that does not exist")
    with roster.lock:
        burned = 0
        past = {s: w for s in seats if (w := past_holder(roster, s, epoch))}
        for w in past.values():
            burned += roster.past_bonds.get(w, 0)
            roster.past_bonds[w] = 0
            roster.burned_bonds.add(w)
        now = [s for s in seats if s not in past]
        fresh = [s for s in now if s not in roster.tombstoned]
        if roster.hold is not None:
            roster.hold.burn(list(past.values()) + [(s, roster.bond_key.get(s)) for s in now])
        for s in now:
            burned += roster.stake.get(s, 0)
            roster.stake[s] = 0
            roster.tombstoned.add(s)
        roster.burned += burned
    opened = None
    if fresh and roster.tombstone_reepoch:
        opened = roster.reepoch()
    return {"seats_burned": len(seats), "burned": burned, "to_fund": burned, "refused_copy_value": victim_loss,
            "opened": opened}

class Checker:

    def __init__(self, seat: str, P: Params, roster: Roster, net, memdir: str | None, behavior="honest"):
        self.seat, self.P, self.roster, self.net, self.behavior = seat, P, roster, net, behavior
        self.fold_found = []
        self.sk = SigningKey.generate()
        self.ring = {}
        self.held = set()
        self.bsk, self.bpk, self.bpop = bls.keygen()
        if getattr(P, "hidden_toll_agg", False):
            from . import tollagg
            self.tsk, tpk = tollagg.keygen()
            if not hasattr(roster, "toll_keys"):
                roster.toll_keys = {}
            roster.toll_keys[seat] = tpk
        self.bring = {}
        self.bad_consume = False
        path = ":memory:" if memdir is None else os.path.join(memdir, f"{seat}_{self.vk.hex()[:8]}.db")
        self.mem = Memory(path)
        self.calls = 0
        self.batch = compact.Batcher(P.compact_batch)
        self.sigs = sigbatch.SigBatcher(P.signature_queue) if P.batch_signatures and P.signature_queue else None
        self.open = {}
        self.cases = set()
        self.reload()
        self.total_rows = {}

        self.total_keys, self.total_past = {}, []
        self.confessions = []
        self.total_hook = None
        self.slock = threading.Lock()
        self.pre_claim = None
        self.gf_commit = None

        self.gf_check = None

        self.gf_wire = None

    @property
    def vk(self) -> bytes:
        return self.sk.verify_key.encode()

    def rotate_key(self) -> bytes:

        r = self.roster
        if not r.key_rotation:
            raise Refused("key rotation is off")
        now, nxt = r.current(), r.current() + 1
        cur = self.key_for(now)
        sk = SigningKey.generate()
        bk = None
        if getattr(r, "bls_rotation", False):
            bk = bls.keygen()
        r.announce_key(self.seat, sk.verify_key.encode(),
                       cur.sign(rotate_msg(self.seat, nxt, sk.verify_key.encode(), bk[1] if bk else None)).signature, nxt,
                       (bk[1], bk[2]) if bk else None)
        if bk:
            self.bring[nxt] = bk
        self.ring[nxt] = sk
        self.held.add(sk.verify_key.encode())
        return sk.verify_key.encode()

    def _sk(self, e):

        if e is None or not self.roster.key_rotation:
            return self.sk
        return self.key_for(e)

    def _osk(self, te):

        if getattr(self.P, "take_head", False) and getattr(self.P, "take_epoch", False) and \
                self.roster.key_rotation and _int(te):
            try:
                return self.key_for(te)
            except Exception:
                pass
        return self._sk(None)

    def _clock(self) -> int:

        return self.roster.current()

    def _osign(self, bd: bytes, te):

        P = self.P
        if key_now_on(P, self.roster):
            ks = self._clock()
            try:
                return objection_sign(P, self.roster, self.key_for(ks), bd, self.seat, te, ks)
            except Exception:
                pass
            return objection_sign(P, self.roster, self._osk(te), bd, self.seat, te, ks)
        return objection_sign(P, self.roster, self._osk(te), bd, self.seat, te)

    def _ke(self, body):

        try:
            return key_epoch(self.P, self.roster, body)
        except Exception:
            return None

    def _holds(self, vk: bytes) -> bool:

        return vk == self.vk or (self.roster.key_rotation and vk in self.held)

    def key_for(self, e: int) -> SigningKey:

        r = self.roster
        rk = r.key(e, self.seat) if 0 <= e <= r.current() else None
        if rk is None:
            raise Silent(f"{self.seat}: no place in epoch {e}")
        for k, sk in self.ring.items():
            if sk.verify_key.encode() == rk.encode():
                if not r.key_live(k, r.current(), self.P.epoch_grace):
                    raise Silent(f"{self.seat}: its key of period {k} is past its two epochs")
                return sk
        raise Silent(f"{self.seat}: no key for epoch {e} (never held, or retired)")

    def bsk_for(self, e: int):

        r = self.roster
        if not bls_rotating(r):
            return self.bsk
        pk = r.bls_key(e, self.seat) if 0 <= e <= r.current() else None
        if pk is None:
            raise Silent(f"{self.seat}: no BLS key in epoch {e}")
        for k, (bsk, bpk, _) in self.bring.items():
            if bpk == pk:
                if not r.key_live(r.bls_period(self.seat, pk.hex()), r.current(), self.P.epoch_grace):
                    raise Silent(f"{self.seat}: its BLS key of period {k} is past its two epochs")
                return bsk
        raise Silent(f"{self.seat}: no BLS key for epoch {e} (never held, or retired)")

    def retire_keys(self) -> list:

        r = self.roster
        gone = [k for k in self.ring if not r.key_live(k, r.current(), self.P.epoch_grace)]
        for k in gone:
            del self.ring[k]
        for k in [k for k in self.bring if not r.key_live(k, r.current(), self.P.epoch_grace)]:
            del self.bring[k]
        return sorted(gone)

    def _gf_wire_here(self):

        return None if self.gf_wire is None else (lambda w: self.gf_wire(self.seat, w))

    def reload(self):

        self.open = self.mem.locked() if self.P.fixes["open_durable"] else {}

    def _sig(self, bd: bytes, serial: int, total=None, ke=None) -> bytes:
        sk = self._sk(ke)
        if getattr(self.P, "sign_epoch", False):
            es = self.roster.current()
            if total is None:
                return sk.sign(at_epoch(sig_msg(bd, self.seat, serial), es)).signature + es.to_bytes(4, "big")
            t, e = total
            return sk.sign(at_epoch(sig_msg_t(bd, self.seat, serial, t, e), es)).signature + \
                t.to_bytes(8, "big") + e.to_bytes(4, "big") + es.to_bytes(4, "big")
        if total is None:
            return sk.sign(sig_msg(bd, self.seat, serial)).signature
        t, e = total
        return sk.sign(sig_msg_t(bd, self.seat, serial, t, e)).signature + \
            t.to_bytes(8, "big") + e.to_bytes(4, "big")

    def _new_head_epoch_ok(self, P, old: dict, bd: bytes, body: dict):

        ne, now = body["new_head"]["epoch"], self.roster.current()
        own = strike_epochs(P, self.roster, old, bd,
                            body if getattr(P, "strike_vouch", False) or getattr(P, "strike_wire", False) else None)

        crossed = sum(1 for h in own if _int(h) and ne < h <= now) if _int(ne) else 0
        if P.fixes["epoch_current"] and not now - crossed - P.epoch_grace <= ne <= now:
            raise Refused("the new head does not carry the current epoch (or the one before)")
        return ne, now, own

    def _my_epoch_ok(self, head: dict):
        e = check_epoch(self.P, self.roster, head)
        k = self.roster.key(e, self.seat)
        if k is None or not self._holds(k.encode()):
            raise Silent(f"{self.seat}: not this head's seat (no handover for heads in flight)")

    def _released(self, rels, consumer: str, held: bytes, kind: str):

        if not self.P.fixes["abandonment"]:
            return None
        for x in (rels if isinstance(rels, list) else []):
            b = rel_binding(self.P, x) if isinstance(x, dict) else None
            if b is None:
                continue
            body = x["body"]
            match = (H("consume", consumer, b) == held) if kind == "nul" else (body_digest(body) == held)
            if match and abandonment_ok(self.P, self.roster, x, body["old_head"]["account"], b, fresh=True) is None:
                return x
        return None

    def _latest(self, prefix_key):

        row, g = None, 0
        while True:
            r = self.mem.lookup(prefix_key if g == 0 else H("gen", prefix_key, g))
            if r is None:
                return row
            row, g = r, g + 1

    def _claim_gen(self, prefix_key, want: bytes, make_sig, rels, consumer: str, kind: str, cert_blob=b"", extra=None,
                   path_fn=None, nul=None):

        g, blob = 0, cert_blob
        while True:
            key = prefix_key if g == 0 else H("gen", prefix_key, g)
            r = self.mem.claim(key, want, make_sig, blob)
            if r[0] != "conflict":
                return r
            if path_fn is not None:
                path = path_fn(r[3])
                if not path:
                    return r
                blob = canon({"release": path[0]["rel"], "body": path[-1]["body"], "spent_by": path[-1]["spent_by"],
                              "path": path, "cert": cert_blob.decode() if isinstance(cert_blob, bytes) else ""})
                if not self._defense_fits(nul, blob):
                    return r
                g += 1
                continue
            rel = self._released(rels, consumer, r[3], kind)
            if rel is None:
                return r
            ex = extra(rel) if callable(extra) else extra
            blob = canon(dict(ex or {}, release=rel,
                              cert=cert_blob.decode() if isinstance(cert_blob, bytes) else ""))
            if not self._defense_fits(nul, blob):
                return r
            g += 1

    def _claim_nul(self, prefix: str, nul: bytes, fold, consumer: str, binding: bytes, make_sig):

        rels, extra = fold.get("releases"), None
        if self.P.fixes["release_same_head"] and rels:
            nb, sb = fold.get("release_body"), fold.get("spent_by")
            ok = isinstance(nb, dict) and rel_binding(self.P, {"body": nb}) == binding and \
                nb["old_head"]["account"] == consumer
            rl = rels if isinstance(rels, list) else []
            chain = self.P.fixes["release_chain"]
            sbs = sb if (chain and isinstance(sb, list)) else [sb] * len(rl)
            keep, ext = [], {}
            for i, x in enumerate(rl):
                if not (ok and isinstance(x, dict) and isinstance(x.get("body"), dict)):
                    continue

                nxt = rl[i + 1] if chain and i + 1 < len(rl) else None
                tgt = nxt["body"] if isinstance(nxt, dict) and isinstance(nxt.get("body"), dict) else nb
                si = sbs[i] if i < len(sbs) else None
                if release_target_ok(self.P, self.roster, x, tgt, nul, si):
                    if self.P.fixes["one_validation"]:
                        e = {"rel": x, "body": tgt,
                             "spent_by": _spent_by_entry(self.P, si)}
                        try:
                            if release_edge(self.P, self.roster, json.loads(canon(e)), nul) is None:
                                continue
                        except Exception:
                            continue
                    keep.append(x)
                    ext[id(x)] = {"body": tgt, "spent_by": _spent_by_entry(self.P, si)}
            rels = keep
            extra = lambda rel: ext.get(id(rel))
            if self.P.fixes["release_path"] and self.P.fixes["abandonment"]:
                return self._claim_gen(H(prefix, nul), H("consume", consumer, binding), make_sig, rels, consumer,
                                       "nul", path_fn=self._path_fn(rl, sbs, nb, nul, consumer, binding, ok, chain),
                                       nul=nul)
        return self._claim_gen(H(prefix, nul), H("consume", consumer, binding), make_sig, rels, consumer, "nul",
                               extra=extra, nul=nul)

    def _path_fn(self, rl, sbs, nb, nul, consumer, binding, ok, chain):

        P, edges = self.P, {}
        for i, x in enumerate(rl):
            if not (ok and isinstance(x, dict) and isinstance(x.get("body"), dict)):
                continue
            nxt = rl[i + 1] if chain and i + 1 < len(rl) else None
            tgt = nxt["body"] if isinstance(nxt, dict) and isinstance(nxt.get("body"), dict) else nb
            si = sbs[i] if i < len(sbs) else None
            a, b = rel_binding(P, x), rel_binding(P, {"body": tgt})
            if a is None or b is None or a == b or x["body"]["old_head"]["account"] != consumer:
                continue
            if abandonment_ok(P, self.roster, x, consumer, a, fresh=True) is not None:
                continue
            if not release_target_ok(P, self.roster, x, tgt, nul, si):
                continue
            entry = {"rel": x, "body": tgt, "spent_by": _spent_by_entry(P, si)}
            if P.fixes["path_snapshot"]:

                try:
                    entry = json.loads(canon(entry))
                except Exception:
                    continue
            if P.fixes["one_validation"]:

                try:
                    stored = json.loads(canon(entry))
                except Exception:
                    continue
                if release_edge(P, self.roster, stored, nul) != ((consumer, a.hex()), (consumer, b.hex())):
                    continue
            edges.setdefault(H("consume", consumer, a), []).append((H("consume", consumer, b), entry))
        want = H("consume", consumer, binding)

        def path_fn(held):
            todo, seen = [(held, [])], {held}
            while todo:
                node, path = todo.pop(0)
                for nxt, e in edges.get(node, ()):
                    if nxt == want:
                        return path + [e]
                    if nxt not in seen:
                        seen.add(nxt)
                        todo.append((nxt, path + [e]))
            return None
        return path_fn

    def defenses(self, nul: bytes) -> list:

        if self.behavior == "silent":
            raise Silent(self.seat)
        return self._stored_defense(nul)

    def _stored_defense(self, nul: bytes, extra_blob=None) -> list:

        out, seen = [], set()
        dedup = self.P.fixes["defense_cap_at_signing"]
        blobs = []
        for prefix in ("cnul", "nul"):
            g = 1
            while True:
                r = self.mem.lookup(H("gen", H(prefix, nul), g))
                if r is None:
                    break
                blobs.append(r[3])
                g += 1
        if extra_blob is not None:
            blobs.append(extra_blob)
        for b in blobs:
            for e in _entries_of_blob(b):
                if dedup:
                    try:
                        d = canon(e)
                    except Exception:
                        continue
                    if d in seen:
                        continue
                    seen.add(d)
                out.append(e)
        return out

    def _defense_fits(self, nul, blob) -> bool:

        if nul is None or not self.P.fixes["defense_cap_at_signing"]:
            return True
        entries = self._stored_defense(nul, blob)
        if len(entries) > self.P.defense_reply_cap:
            return False
        for e in entries:
            try:
                if len(canon(e)) > self.P.defense_entry_bytes or not nest_ok(e, check_depth(self.P)):
                    return False
            except Exception:
                return False
        return True

    @own_queue
    def abandon(self, body: dict, owner: dict) -> dict:

        self.calls += 1
        if self.behavior == "silent":
            raise Silent(self.seat)
        P = self.P
        size_ok(P, body, owner)
        if P.fixes["entry_snapshot"]:
            try:
                body, owner = json.loads(canon([body, owner]))
            except Exception:
                raise Refused("malformed transition")
        binding = rel_binding(P, {"body": body})
        if binding is None:
            raise Refused("malformed transition")
        head = body["old_head"]
        by_signers = P.fixes["abandon_by_signers"]
        if self.seat not in (signer_places(P, self.roster, head) if by_signers else verifier_places(P, self.roster, head)):
            raise Refused("not a " + ("signer" if by_signers else "verifier") + " of this transition's head")
        self._my_epoch_ok(head)
        sk = self.sk
        if self.roster.key_rotation:
            try:
                sk = self.key_for(fate_key_epoch(P, self.roster, body))
            except Silent:
                raise Refused("this place's key for the transition's epoch is past its two epochs")
        why = owner_sig_ok(owner, abandon_msg(binding), head["account"]) if isinstance(owner, dict) else "sig"
        if why == "key":
            raise Refused("the abandonment is not requested by the account's owner")
        if why:
            raise Refused("no valid request by the account's owner")
        if by_signers:
            with self.slock:
                row = self.mem.lookup(H("claim", head["account"], head["index"]))
                if row is not None and row[0] == body_digest(body):
                    raise Refused("this place signed the transition")
                self._not_delivered(binding)
                r = self.mem.claim(H("fate", binding), b"abandon", lambda s: b"")
        else:
            with self.slock:
                self._not_delivered(binding)
                r = self.mem.claim(H("fate", binding), b"abandon", lambda s: b"")
        if r[0] == "conflict":
            raise Refused("this place has accepted the transition")
        return {"seat": self.seat, "sig": sk.sign(abandon_msg(binding)).signature.hex()}

    def _not_delivered(self, binding: bytes):

        if self.P.fixes["delivered_no_abandon"] and self.mem.lookup(H("delivered", binding)) is not None:
            raise Refused("a payee has delivered against this transition: it must complete")

    def note_delivery(self, cert) -> dict:

        self.calls += 1
        if self.behavior == "silent":
            raise Silent(self.seat)
        if self.behavior == "rotten":
            return {"seat": self.seat, "ok": True}
        P = self.P
        cert = cert_copy(P, cert)
        if cert_valid(P, self.roster, cert):
            raise Refused("invalid certificate")
        body = cert.body
        binding = rel_binding(P, {"body": body})
        if binding is None:
            raise Refused("malformed transition")
        head = body["old_head"]
        places = signer_places(P, self.roster, head) if P.fixes["abandon_by_signers"] else \
            verifier_places(P, self.roster, head)
        if self.seat not in places:
            raise Refused("not a place that certifies abandonment of this transition")
        with self.slock:
            row = self.mem.lookup(H("fate", binding))
            if row is not None and row[0] == b"abandon":
                raise Refused("this place abandoned the transition")
            self.mem.claim(H("delivered", binding), b"deliver", lambda s: b"")
        return {"seat": self.seat, "ok": True}

    @own_queue
    def sign(self, req: Certificate, for_node: str | None = None, vouch: bool = False) -> dict:

        try:
            out = self._sign(req, for_node, vouch)
            if getattr(self.P, "chain_seed", False) and isinstance(out, dict) and "sig" in out:
                from . import chainseed
                try:
                    lk = chainseed.sign_link(self.P, self.roster, self.bsk_for(key_epoch(self.P, self.roster, req.body)),
                                             req.body)
                except Silent:
                    lk = None
                if lk is not None:
                    out = dict(out, link=lk)
        except Refused:
            if getattr(self.P, "caught_close", False) and self.behavior == "honest" and \
                    not caught_closed(self.P, self, req.body["old_head"]):
                report_caught(self.P, self.roster, self.net, req, self.seat)
            raise
        if vouch and getattr(self.P, "vouch_k", None) and isinstance(out, dict) and "vouch" not in out and \
                self.behavior == "rotten":
            try:
                out = dict(out, vouch=self._sk(self._ke(req.body)).sign(vouch_msg(body_digest(req.body), self.seat))
                           .signature.hex())
            except Exception:
                pass
        return out

    def _sign(self, req: Certificate, for_node: str | None = None, vouch: bool = False) -> dict:
        self.calls += 1
        if self.behavior in ("silent", "lie_skip", "forge_skip", "malformed_skip", "nested_skip"):
            self.seen = req
            raise Silent(self.seat)
        caught_catch_up(self.P, self.roster, self)
        if self.behavior == "junk_sign":
            return {"serial": 1, "sig": "00" * 64}
        if self.behavior == "refuse_sign":
            raise Refused("refused")
        if self.behavior == "refuse_then_raise":
            raise Refused("refused")
        if self.behavior == "fakeev_sign":
            raise Refused("this head is already spent by another body",
                          evidence=(b"\0" * 32, 1, b"\0" * 64, b"", self.seat))
        size_ok(self.P, req)
        halt = getattr(req, "halt", None)
        if self.P.fixes["sign_snapshot"]:

            try:
                req = deser(ser(req))
            except Exception:
                raise Refused("malformed request")
        P, body = self.P, req.body
        bd = body_digest(body)
        if self.behavior == "rotten":
            serial = 10 ** 9 + self.calls
            out = {"serial": serial, "sig": self._sig(bd, serial, ke=self._ke(body)).hex()}

            if stage1_applies(P, body, self.roster) and self.gf_commit is not None:
                gfc = self.gf_commit(self.seat, gf_msg(bd, self.seat))
                if gfc is not None:
                    out["gfc"] = gfc
            return out
        old = body["old_head"]
        if for_node is None:
            self._my_epoch_ok(old)
        places = signer_places(P, self.roster, old)
        if for_node is None:
            if self.seat not in places:
                raise Refused("not an assigned place for this head")
        else:
            rep_e = self._replacing(old, places, bd, for_node, body)
        full = True
        if P.vouch_k:
            full = bool(vouch)
            if vouch and (for_node is not None or self.seat not in vouch_window(P, places)):
                raise Refused("not a vouching place for this head")
        if getattr(P, "strike", False):
            book = getattr(self.roster, "strike_book", None)
            have = None if book is None else book.paid.get(head_digest(old))
            if have is not None and have != bd:
                raise Refused("strike: this head is recorded paid for another body (O)")
        if new_form(P, self.roster, old):
            raise Refused("this head is spent in the one-request form")
        if payer_convicted(P, self.roster, old):
            raise Refused("the paying account is convicted (bad proof)")
        if caught_closed(P, self, old):
            raise Refused("the slot is closed: a caught payment")
        if body["epoch"] != old["epoch"] or body["roster"] != self.roster.digest(old["epoch"]) or \
                body["places"] != H("places", canon(named_signer_places(P, self.roster, old))).hex():
            raise Refused("body not bound to this head's epoch and sequence")
        seed_round_current(P, self.roster, req)

        why = owner_auth_ok(P, req, self.roster)
        if why:
            raise Refused(why)
        if getattr(P, "checker_passon", False) and for_node is None and self.behavior == "honest":
            if getattr(P, "passon_epoch", False):
                self._new_head_epoch_ok(P, old, bd, body)
            passon_hand(P, self.roster, self.net, req, bd, old, self)
        if not releases_complete(P, req):
            raise Refused("the body lacks releases its owner signed")
        echo_end = self._echo_early(req, old, bd) if for_node is None and getattr(P, "echo_overlap", False) else None
        if P.fixes["skips_assigned"] and not (isinstance(req.skips, list) and len(req.skips) < len(places) and
                                              all(type(s) is str for s in req.skips) and
                                              len(set(req.skips)) == len(req.skips) and set(req.skips) <= set(places)):
            raise Refused("the skip list names a seat twice or one that is not a place for this head")

        gfc = self.gf_commit(self.seat, gf_msg(bd, self.seat)) \
            if stage1_applies(P, body, self.roster) and self.gf_commit is not None else None
        if halt is not None:
            if halt[0].is_set():
                raise Stopped(f"{self.seat}: stopped at the quorum")
            halt[1].append(self.seat)

        if old.get("genesis"):
            if req.prev is not None or not genesis_ok(self.roster, old, P):
                raise Refused("bad opening")
            if not opening_folds_beacon_wire(P, self.roster, body):
                raise Refused("the opening does not fold the wire that bought its beacon")
        else:
            if req.prev is None or not same_head(P, req.prev.body["new_head"], old):
                raise Refused("predecessor binding fails")
            why = full and sigs_ok(P, self.roster, req.prev)
            if why:
                raise Refused("predecessor certificate: " + why)
            why = full and acceptance_ok(P, self.roster, req.prev)
            if why:
                raise Refused("predecessor not accepted by its verifiers: " + why)
        ne, now, own = self._new_head_epoch_ok(P, old, bd, body)
        if P.fixes["burn_boundary"] and any(ne < h <= now for h in self.roster.hard_epochs if h not in own):
            raise Refused("the new head is dated before a burn: it would draw burned seats")
        why = lifetime_ok(P, self.roster, body) or evidence_lock_ok(P, self.roster, body, req.folds)
        if why:
            raise Refused(why)

        folds = req.folds or []
        if len(folds) > P.max_fold:
            raise Refused("fold too large")
        try:
            if [fold_descriptor(f, P) for f in folds] != body["folds"]:
                raise Refused("fold evidence does not match the body")
        except (IndexError, TypeError):
            raise Refused("fold evidence does not match the body")
        values, seen = [], set()
        if not full:
            values = [d.get("amount", 0) if isinstance(d, dict) and _int(d.get("amount")) else 0
                      for d in body["folds"]]
            folds = []
        for f in folds:
            why, value, nul = check_fold(P, self.roster, f, old["account"], old, binding_digest(body),
                                         gf=self._gf_wire_here())
            if why:
                raise Refused("fold refused: " + why)
            if P.fixes["nullifier"]:
                if nul in seen:
                    raise Refused("one credit folded twice in one payment")
                seen.add(nul)
            values.append(value)

        why = full and not getattr(P, "signer_no_proof", False) and \
            Proof.check(P, body, values, self.roster, self.batch.verify)
        if not why and full and getattr(P, "signer_shape", False):
            why = Proof.shape_only(P, body, self.roster)
        if why:
            raise Refused("proof fails: " + why)
        if P.third_band and _int(body.get("due")):
            now = self.roster.clock()
            if not now < body["due"] <= now + P.third_band_window + P.clock_skew:
                raise Refused("the third band's due time is not within its window on this seat's clock")

        if for_node is not None:
            if getattr(P, "rep_skip_query", False):
                self._rep_skip_check(req, old, places, bd, for_node, rep_e)
            return self._reserve_and_claim(req, old, body, bd, values, gfc,
                                           ke=rep_e)
        skipped = list(req.skips)
        if P.fixes["derived_skips"]:
            good = set(valid_signers(P, self.roster, req, places))
            earlier = places[:places.index(self.seat)]
            if getattr(P, "actual_skips", False):
                last = max((earlier.index(s) for s in good if s in earlier), default=-1)
                skipped = sorted(set(skipped) | {s for i, s in enumerate(earlier) if s not in good and
                                                 (s in req.sigs or i < last)})
            else:
                skipped = sorted(set(skipped) | {s for s in earlier if s not in good})
        if P.fixes["all_signers_query_skips"] or self._next_after_skip(req, places):
            for s, ans in query_all(P, self.net, skipped, old["account"], old["index"],
                                    self._skip_ask(old, self._ke(body), bd) if P.fixes["skip_query_later_signer"] else None):
                if P.fixes["skip_answer_verified"] and ans is not None and \
                        not (isinstance(ans, (tuple, list)) and len(ans) == 5 and isinstance(ans[0], bytes)):
                    continue
                if ans and ans[0] != bd:
                    if P.fixes["skip_answer_verified"] and not self._skip_answer_ok(ans, s, old, places):
                        continue
                    if getattr(P, "seed_resign", False) and seed_resign_ok(P, self.roster, ans[3], body):
                        continue
                    raise Refused("a skipped place holds a conflicting signature", evidence=ans)
        if echo_end is not None:
            self._echo_hold(req, old, bd, echo_end)
        if P.fixes["atomic_reservation"]:
            with self.slock:
                out = self._reserve_and_claim(req, old, body, bd, values, gfc, echoed=echo_end is not None)
        else:
            out = self._reserve_and_claim(req, old, body, bd, values, gfc, echoed=echo_end is not None)
        if P.vouch_k and vouch:
            out["vouch"] = self._sk(self._ke(body)).sign(vouch_msg(bd, self.seat)).signature.hex()
        return out

    def _replacing(self, old, places, bd, node, body, stage1=True):

        P = self.P
        book = getattr(self.roster, "strike_book", None)
        if not getattr(P, "strike", False) or book is None:
            raise Refused("strike: Params.strike is off")
        if type(node) is not str or node not in places or self.seat in places:
            raise Refused("strike: not a replacement for a place of this head")
        slot = head_digest(old)
        if node not in book.struck_nodes.get(slot, ()):
            raise Refused("strike: that place is not struck in this slot (R)")
        prev = node
        if getattr(P, "restrike_signer", False):
            from .strike import rep_links
            links = rep_links(P, book, slot, node, again=True)
            if not links or links[-1][0] != self.seat:
                raise Refused("strike: not the last replacement standing for that place (R)")
            prev = links[-2][0] if len(links) > 1 else node
        book.may_replace_sign(prev, self.seat, slot, bd)
        e = book.repe(slot, prev)
        k = None if e is None else self.roster.key(e, self.seat)
        if k is None or not self._holds(k.encode()) or self.seat in self.roster.tombstoned:
            raise Silent(f"{self.seat}: not the replacement's key")
        if stage1 and stage1_applies(P, body, self.roster):
            raise Refused("strike: stage one with a replacement is not built (OPEN)")
        return e

    def echo_take(self, hd: bytes, bd: bytes, blob: bytes) -> bool:

        if self.behavior != "honest":
            return False
        with _ECHO_LOCK:
            held = self.__dict__.setdefault("echo_seen", {}).setdefault(hd, {})
            if bd in held:
                return True
        try:
            c = deser(blob)
            if body_digest(c.body) != bd or head_digest(c.body["old_head"]) != hd or owner_auth_ok(self.P, c) is not None:
                return False
        except Exception:
            return False
        with _ECHO_LOCK:
            held.setdefault(bd, blob)
            self.echo_taken = getattr(self, "echo_taken", 0) + 1
        return True

    def _echo_and_wait(self, req, old, bd):

        P = self.P
        hd = head_digest(old)
        blob = ser(req)
        self.echo_take(hd, bd, blob)
        cs = getattr(self.net, "checkers", {}) if self.net is not None else {}
        sends = [(lambda c=c: c.echo_take(hd, bd, blob)) for c in
                 (cs.get(s) for s in signer_places(P, self.roster, old) if s != self.seat) if c is not None]
        sent = forward_all(P, sends, getattr(self.net, "remote_calls", False))
        self.echo_sent = getattr(self, "echo_sent", 0) + sent
        time.sleep(P.delta if P.echo_w < 0 else P.echo_w)
        if self._holds_other_claim(old, bd):
            return
        with _ECHO_LOCK:
            held = dict(self.__dict__.get("echo_seen", {}).get(hd, {}))
        mine = seed_content(req.body)
        for d, other in held.items():
            if d == bd:
                continue
            try:
                if seed_content(deser(other).body) == mine:
                    continue
            except Exception:
                continue
            if getattr(P, "echo_release", False) and double_body_payer(P, self.roster, other, req) is None:
                continue
            if getattr(P, "head_convict", False):
                convict_double(P, self.roster, other, req)
            raise Refused("rule E: another body of this slot is held; this place signs neither")

    def echo_in(self, hd: bytes, bd: bytes, req) -> None:

        if self.behavior != "honest" or not isinstance(bd, bytes):
            return
        with _ECHO_LOCK:
            held = self.__dict__.setdefault("echo_lazy", {}).setdefault(hd, {})
            if bd not in held and len(held) < 4:
                held[bd] = req

    def echo_digest_in(self, hd: bytes, bd: bytes, sender) -> None:

        if self.behavior != "honest" or not isinstance(bd, bytes):
            return
        with _ECHO_LOCK:
            held = self.__dict__.setdefault("echo_dig", {}).setdefault(hd, {})
            if bd not in held and len(held) < 4:
                held[bd] = getattr(sender, "seat", sender)

    def echo_pull(self, hd: bytes, bd: bytes):

        if self.behavior != "honest":
            return None
        with _ECHO_LOCK:
            return self.__dict__.get("echo_lazy", {}).get(hd, {}).get(bd)

    def _holds_other_claim(self, old, bd) -> bool:

        row = self.mem.lookup(H("claim", old["account"], old["index"]))
        return row is not None and row[0] != bd

    def _echo_early(self, req, old, bd) -> float:

        P, hd = self.P, head_digest(old)
        self.echo_in(hd, bd, req)
        cs, sent = getattr(self.net, "checkers", {}) if self.net is not None else {}, 0
        dig = getattr(P, "pass_digests", False)
        sends = []
        for s in signer_places(P, self.roster, old):
            c = cs.get(s) if s != self.seat else None
            if c is not None:
                if dig:
                    sends.append(lambda c=c: c.echo_digest_in(hd, bd, self))
                else:
                    sends.append(lambda c=c: c.echo_in(hd, bd, req))
        sent = forward_all(P, sends, getattr(self.net, "remote_calls", False))
        self.echo_sent = getattr(self, "echo_sent", 0) + sent
        if dig:
            with _ECHO_LOCK:
                self.roster.echo_digest_bytes = getattr(self.roster, "echo_digest_bytes", 0) + 64 * sent
        return time.monotonic() + (P.delta if P.echo_w < 0 else P.echo_w)

    def _echo_hold(self, req, old, bd, end: float) -> None:

        left = end - time.monotonic()
        if left > 0:
            time.sleep(left)
        if self._holds_other_claim(old, bd):
            return
        hd = head_digest(old)
        with _ECHO_LOCK:
            held = list(self.__dict__.get("echo_lazy", {}).get(hd, {}).items()) + \
                list(self.__dict__.get("echo_seen", {}).get(hd, {}).items())
            digs = [(d, snd) for d, snd in self.__dict__.get("echo_dig", {}).get(hd, {}).items()
                    if d != bd and d not in {x for x, _ in held}]
        cs = getattr(self.net, "checkers", {}) if self.net is not None else {}
        for d, snd in digs:
            snd = cs.get(snd) if not hasattr(snd, "echo_pull") else snd
            other = snd.echo_pull(hd, d) if hasattr(snd, "echo_pull") else None
            with _ECHO_LOCK:
                self.roster.echo_pulls = getattr(self.roster, "echo_pulls", 0) + 1
            if other is not None:
                held.append((d, other))
        for d, other in held:
            if d == bd:
                continue
            try:
                c = other if isinstance(other, Certificate) else deser(other)
                if body_digest(c.body) != d:
                    continue
            except Exception:
                continue
            if double_body_payer(self.P, self.roster, c, req) is None:
                continue
            if getattr(self.P, "head_convict", False):
                convict_double(self.P, self.roster, ser(c), req)
            raise Refused("rule E: another body of this slot is held; this place signs neither")

    def _reserve_and_claim(self, req, old, body, bd, values, gfc=None, make=None, ke=None, echoed=False):

        P = self.P
        if P.fixes["abandon_by_signers"]:
            fr = self.mem.lookup(H("fate", rel_binding(P, {"body": body})))
            if fr is not None and fr[0] == b"abandon":
                raise Refused("this place abandoned this transition")
        if getattr(P, "echo_wait", False) and not echoed:
            self._echo_and_wait(req, old, bd)

        now = self.roster.current()
        held = self.open
        self.open = {k: v for k, v in self.open.items()
                     if self.roster.age(v[1] - P.fold_window, now, P.fixes["windows_in_time"]) <= P.fold_window}
        if len(self.open) < len(held) and P.fixes["open_durable"]:
            self.mem.unlock([k for k in held if k not in self.open])
        mine = H("claim", old["account"], old["index"])
        resign = None
        if getattr(P, "seed_resign", False):
            row0 = self.mem.lookup(mine)
            if row0 is not None and row0[0] != bd and seed_resign_ok(P, self.roster, row0[3], body):
                resign = H("resign", old["account"], old["index"])
        rate = body_rate(P, self.roster, body)
        if is_hidden(body):
            amount = band_stake(P, body, rate)
        else:
            amount = usd_up(sum(o["amount"] for o in body["outputs"]), rate)
        if P.fixes["full_value_at_risk"] and not is_hidden(body):
            amount = usd_up(old["balance"] + old["fee_credit"] + sum(values), rate)
        entry = (amount, body["new_head"]["epoch"] + P.fold_window)
        if P.fixes["totals_sound"] and self.roster.age(body["new_head"]["epoch"], now, P.fixes["windows_in_time"]) \
                > P.epoch_grace:
            raise Refused("the new head's epoch passed while this place was checking")
        if P.fixes["atomic_reservation"]:
            row = self.mem.lookup(mine)
            if row is not None and row[0] != bd and resign is None:
                if getattr(P, "head_convict", False):
                    convict_double(P, self.roster, row[3], req)
                raise Refused("this head is already spent by another body",
                              evidence=(row[0], row[1], row[2], row[3], self.seat))
            if row is None and P.fixes["exposure_lock"] and not P.stake_epoch_cover and \
                    self.exposure(amount - self.open.get(mine, (0, 0))[0]) > self.roster.stake.get(self.seat, 0):
                raise Silent(f"{self.seat}: stake fully locked by open heads")
            if self.pre_claim:
                self.pre_claim(amount)
        elif mine not in self.open:
            if P.fixes["exposure_lock"] and not P.stake_epoch_cover and \
                    self.exposure(amount) > self.roster.stake.get(self.seat, 0):
                raise Silent(f"{self.seat}: stake fully locked by open heads")
            self.open[mine] = entry
            if self.pre_claim:
                self.pre_claim(amount)

        blob = ser(with_carried_releases(P, req.light(), req))
        if P.fixes["answer_at_sign"] and not blob_depth_ok(blob, check_depth(P)):
            row = self.mem.lookup(mine)
            if row is not None and row[0] != bd and resign is None:
                if getattr(P, "head_convict", False):
                    convict_double(P, self.roster, row[3], req)
                raise Refused("this head is already spent by another body",
                              evidence=(row[0], row[1], row[2], row[3], self.seat))
            if row is None:
                raise Refused("request nests too deep to be answered in a skip check")
        stated = None
        if P.stated_totals:
            tot = sum(a for k, (a, _) in self.open.items() if k != mine) + amount
            stated = (self.total_hook(tot) if self.total_hook else tot, now)
        book = None
        if getattr(P, "strike", False):
            book = getattr(self.roster, "strike_book", None)
            if book is None:
                raise Refused("strike: no roster record of paid slots to check (O, F6)")
        with (book.lock if book is not None else _NoLock()):
            if book is not None:
                have = book.paid.get(head_digest(old))
                if have is not None and have != bd:
                    raise Refused("strike: this head is recorded paid for another body (O)")
            if getattr(P, "stall_redraw", False):
                from .stallredraw import stated_refuses
                why = stated_refuses(self, old, 0, bd)
                if why:
                    raise Refused(why)
            r = self.mem.claim(mine if resign is None else resign, bd,
                               make or (lambda serial: self._sig(bd, serial, stated,
                                                                 self._ke(body) if ke is None else ke)), blob,
                               entry if P.fixes["open_durable"] and resign is None else None)
        if r[0] == "conflict":
            if getattr(P, "head_convict", False):
                convict_double(P, self.roster, r[4], req)
            raise Refused("this head is already spent by another body", evidence=(r[3], r[1], r[2], r[4], self.seat))
        if P.fixes["atomic_reservation"] and r[0] == "new":
            self.open[mine] = entry
        out = {"serial": r[1], "sig": r[2].hex()}
        if gfc is not None:
            out["gfc"] = gfc
        return out

    def recommit(self, body: dict) -> dict:

        size_ok(self.P, body)
        try:
            body = json.loads(canon(body))
            old, bd = body["old_head"], body_digest(body)
            row = self.mem.lookup(H("claim", old["account"], old["index"]))
            applies = stage1_applies(self.P, body, self.roster)
        except Exception:
            raise Refused("malformed request")
        if not self.P.fixes["stage1_recommit"] or not applies or self.gf_commit is None:
            raise Refused("no second commitment here")
        if row is None or row[0] != bd:
            raise Refused("this seat has not signed this body")
        gfc = self.gf_commit(self.seat, gf_msg(bd, self.seat))
        if gfc is None:
            raise Silent(f"{self.seat}: no Guy Fawkes commitment")
        return gfc

    def _skip_answer_ok(self, ans, seat, old, places) -> bool:

        try:
            d, serial, sig, blob, who = ans
            if who != seat or seat not in places:
                return False
            if self.P.fixes["skip_answer_contained"] and not blob_depth_ok(blob, check_depth(self.P)):
                return False
            c = deser(blob)
            if c is None or c.digest() != d or not same_head(self.P, c.body["old_head"], old):
                return False
            if self.P.fixes["skip_answer_owner"] and owner_auth_ok(self.P, c) is not None:
                return False
            e = key_epoch(self.P, self.roster, c.body)
            seat_verify(self.roster.key(e, seat), d, seat, serial, sig)
            return True
        except (BadSignatureError, ValueError, TypeError, KeyError, AttributeError, Refused):
            return False
        except Exception:
            if not self.P.fixes["skip_answer_contained"]:
                raise
            return False

    def exposure(self, extra: int = 0) -> float:

        P = self.P
        share = (1 + P.stake_margin) / ((2 * P.n - P.m) * (1 - tail(P.v, P.rotten_bound, 2 * P.u - P.v)))
        return share * (sum(a for a, _ in self.open.values()) + extra)

    def _next_after_skip(self, req, places) -> bool:

        if not req.skips:
            return False
        i = places.index(self.seat)
        return i > 0 and places[i - 1] in req.skips

    def _skip_ask(self, old, ke=None, bd=None):

        f = self._skip_ask_inner(old, ke)
        if bd is None or not getattr(self.P, "pass_digests", False):
            return f
        return lambda seat: dict(f(seat), have=bd.hex())

    def _skip_ask_inner(self, old, ke=None):

        if (ke is None or not self.roster.key_rotation) and getattr(self.P, "sign_epoch", False):
            es = self.roster.current()
            return lambda seat: {"head": old, "from": self.seat, "es": es,
                                 "sig": self.sk.sign(at_epoch(skip_ask_msg(old, seat, self.seat), es)).signature.hex()}
        if ke is None or not self.roster.key_rotation:
            return lambda seat: {"head": old, "from": self.seat,
                                 "sig": self.sk.sign(skip_ask_msg(old, seat, self.seat)).signature.hex()}
        sk = self.key_for(ke)
        return lambda seat: {"head": old, "from": self.seat, "epoch": ke,
                             "sig": sk.sign(skip_ask_msg(old, seat, self.seat, ke)).signature.hex()}

    def _rep_skip_check(self, req, old, places, bd, node, e):

        P = self.P
        if not P.fixes["skip_query_later_signer"]:
            return
        i = places.index(node)
        good = set(valid_signers(P, self.roster, req, places))
        skipped = sorted(set(s for s in req.skips if s in places[:i]) | {s for s in places[:i] if s not in good})
        sk = self.key_for(e) if self.roster.key_rotation else self.sk

        def ask(seat):
            return {"head": old, "from": self.seat, "for": node, "epoch": e,
                    "sig": sk.sign(rep_skip_ask_msg(old, seat, self.seat, node, e)).signature.hex()}
        for s, ans in query_all(P, self.net, skipped, old["account"], old["index"], ask):
            if ans is None or not (isinstance(ans, (tuple, list)) and len(ans) == 5 and isinstance(ans[0], bytes)):
                continue
            if ans[0] != bd and self._skip_answer_ok(ans, s, old, places):
                raise Refused("a skipped place holds a conflicting signature", evidence=ans)

    def _rep_skip_ask_ok(self, ask, old, places) -> bool:

        try:
            if not (getattr(self.P, "strike", False) and getattr(self.P, "rep_skip_query", False)):
                return False
            book = getattr(self.roster, "strike_book", None)
            who, node, e = ask["from"], ask["for"], ask["epoch"]
            if book is None or type(node) is not str or node not in places[places.index(self.seat) + 1:] or who in places:
                return False
            if node not in book.struck_nodes.get(head_digest(old), ()) or book.rep(head_digest(old), node) != who or \
                    book.repe(head_digest(old), node) != e or type(e) is not int:
                return False
            r = self.roster
            if r.key_rotation and not r.key_live(e, r.current(), self.P.epoch_grace):
                return False
            r.key(e, who).verify(rep_skip_ask_msg(old, self.seat, who, node, e), bytes.fromhex(ask["sig"]))
            return True
        except Exception:
            return False

    def _skip_ask_ok(self, ask, account, index) -> bool:

        try:
            old, who = ask["head"], ask["from"]
            if not head_shape_ok(old) or (old["account"], old["index"]) != (account, index):
                return False
            places = signer_places(self.P, self.roster, old)
            if self.seat not in places:
                return False
            if "for" in ask:
                return self._rep_skip_ask_ok(ask, old, places)
            if who not in places[places.index(self.seat) + 1:]:
                return False
            e = check_epoch(self.P, self.roster, old)
            if self.roster.key_rotation:
                ke, r = ask["epoch"], self.roster
                if type(ke) is not int or not 0 <= ke <= r.current() or \
                        not r.key_live(ke, r.current(), self.P.epoch_grace) or not same_holder(r, who, e, ke):
                    return False
                VerifyKey(bytes.fromhex(r.epochs[ke][who])).verify(skip_ask_msg(old, self.seat, who, ke),
                                                                   bytes.fromhex(ask["sig"]))
                return True
            k = self.roster.epochs[e][who]
            if getattr(self.P, "sign_epoch", False):
                es, now = ask.get("es"), self.roster.current()
                if type(es) is not int or not e <= es <= now or now - es > self.P.epoch_grace:
                    return False
                VerifyKey(bytes.fromhex(k)).verify(at_epoch(skip_ask_msg(old, self.seat, who), es),
                                                   bytes.fromhex(ask["sig"]))
                return True
            VerifyKey(bytes.fromhex(k)).verify(skip_ask_msg(old, self.seat, who), bytes.fromhex(ask["sig"]))
            return True
        except Exception:
            return False

    def query(self, account: str, index: int, ask=None):

        if self.behavior == "silent":
            raise Silent(self.seat)
        if self.behavior == "refuse_then_raise":
            raise Refused("not answering")
        if self.behavior == "rotten":
            return None
        if self.behavior == "lie_skip":
            return (os.urandom(32), 1, os.urandom(64), b"", self.seat)
        if self.behavior == "malformed_skip":
            return ("x",)
        if self.behavior == "nested_skip":
            return (os.urandom(32), 1, os.urandom(64), b"[" * 200_000 + b"]" * 200_000, self.seat)
        if self.behavior == "forge_skip" and getattr(self, "seen", None) is not None:
            c = deser(ser(self.seen.light()))
            c.body = dict(c.body, fee=c.body.get("fee", 0) + 1)
            d = c.digest()
            return (d, 1, self._sig(d, 1, ke=self._ke(c.body)), ser(c), self.seat)
        if self.P.fixes["skip_query_later_signer"] and not self._skip_ask_ok(ask, account, index):
            return None
        if isinstance(ask, dict) and new_form(self.P, self.roster, ask["head"]):
            return None
        row = self._latest(H("claim", account, index))
        if row is not None and self.P.fixes["skip_query_later_signer"]:
            c = deser(row[3])
            if c is None or not same_head(self.P, c.body["old_head"], ask["head"]):
                return None
        if row is None:
            return None
        if getattr(self.P, "pass_digests", False) and isinstance(ask, dict) and ask.get("have") == row[0].hex():
            with _ECHO_LOCK:
                self.roster.query_digest_answers = getattr(self.roster, "query_digest_answers", 0) + 1
            return (row[0], row[1], row[2], b"", self.seat)
        return (row[0], row[1], row[2], row[3], self.seat)

    @own_queue
    def consume(self, fold, consumer: str, consumer_head: bytes, ke: int | None = None, for_node: str | None = None,
                es: int | None = None) -> dict:

        self.calls += 1
        if self.behavior == "silent":
            raise Silent(self.seat)
        if self.behavior == "block_consume":
            raise Refused("credit already consumed by another fold", evidence=("consume-conflict", self.seat, "00" * 32))
        if self.behavior == "none_consume":
            return None
        if self.behavior == "badsig_consume":
            return {"sig": "zz"}
        if self.behavior == "refuse_consume":
            raise Refused("refused")
        fold = fold_copy(self.P, fold)
        P, cert = self.P, fold["cert_obj"]
        nul = credit_nullifier(cert, fold["out"], P) if self.behavior != "rotten" else H("credit", cert.digest(), fold["out"])
        rot = bls_rotating(self.roster)
        msg = consume_msg(nul, consumer, consumer_head, ke if rot else None,
                          carried_digest(carried_releases(P, fold)))
        if getattr(P, "sign_epoch", False) and self.behavior != "rotten":
            if for_node is not None and getattr(P, "vouch_epoch", False):
                if not consume_epoch_ok(P, self.roster, check_epoch(P, self.roster, cert.spent_head()), es, True,
                                        use_slot_burns(P, self.roster, nul, consumer, consumer_head)):
                    raise Refused("the approval names an epoch of signing it may not (vouch_epoch)")
            elif es != self.roster.current():
                raise Refused("the approval names an epoch of signing other than now (sign_epoch)")
        msg = consume_at(P, msg, es)
        if self.bad_consume:
            return {"seat": self.seat, "sig": bls.sign(self.bsk, msg + b"x").hex()}
        if self.behavior == "rotten":
            return {"seat": self.seat, "sig": bls.sign(self.bsk, msg).hex()}
        head = cert.spent_head()
        if for_node is not None:
            if rot and (type(ke) is not int or not check_epoch(P, self.roster, head) <= ke <= self.roster.current()):
                raise Refused("the approval names no key epoch it may")
            bsk = self._replacing_consume(head, nul, consumer, consumer_head, for_node)
        else:
            self._my_epoch_ok(head)
            bsk = self.bsk
            if rot:
                if type(ke) is not int or not check_epoch(P, self.roster, head) <= ke <= self.roster.current():
                    raise Refused("the approval names no key epoch it may")
                bsk = self.bsk_for(ke)
            if self.seat not in signer_places(P, self.roster, head):
                raise Refused("not a signer place of the paying head")
        from_ring = ring_origin(P, fold)
        why = ring_origin_ok(P, self.roster, fold) if from_ring else (sigs_ok(P, self.roster, cert) or owner_auth_ok(P, cert, self.roster))
        if why:
            raise Refused(("ring origin: " if from_ring else "credit certificate: ") + why)
        if not addressed_to(P, cert.body["outputs"][fold["out"]], consumer, fold):
            raise Refused("credit not addressed to this account")
        why = recipient_auth_ok(P, fold, nul, consumer, consumer_head)
        if why:
            raise Refused(why)
        if P.fixes["deadline"] and not getattr(P, "late_fold", False) and \
                self.roster.age(cert.body["new_head"]["epoch"], self.roster.current(),
                                P.fixes["windows_in_time"]) > P.fold_window:
            raise Refused("credit past its acceptance deadline")
        row = self._latest(H("claim", head["account"], head["index"]))
        notice = None
        if from_ring:
            rdg = bytes.fromhex(self.roster.ring_of_body[cert.digest().hex()])
            if row is not None and row[0] != rdg:
                raise Refused("this seat signed another body of the paying head")
        elif P.payee_vouch:
            notice = self._vouch(cert, row)
        elif row is not None and row[0] != cert.digest() and not (
                getattr(P, "seed_resign", False) and
                (self.mem.lookup(H("resign", head["account"], head["index"])) or (None,))[0] == cert.digest()):
            raise Refused("this seat signed another copy of the paying head",
                          evidence=("conflict", row[3], ser(cert.light())))
        r = self._claim_nul("cnul", nul, fold, consumer, consumer_head, lambda s: bls.sign(bsk, msg))
        if r[0] == "conflict":
            no = Refused("credit already consumed by another fold", evidence=("consume-conflict", self.seat, r[2].hex()))
            no.notice = notice
            raise no
        out = {"seat": self.seat, "sig": r[2].hex()}
        if notice is not None:
            out["notice"] = notice
        return out

    def _replacing_consume(self, head, nul, consumer, binding, node):

        P = self.P
        book = getattr(self.roster, "strike_book", None)
        if not (getattr(P, "strike", False) and getattr(P, "strike_vouch", False)) or book is None:
            raise Refused("strike: Params.strike_vouch is off")
        places = signer_places(P, self.roster, head)
        if type(node) is not str or node not in places or self.seat in places or \
                self.seat in verifier_places(P, self.roster, head):
            raise Refused("strike: not a replacement for a consume place of this credit")
        slot = strike_use_slot(nul, consumer)
        if node not in book.struck_nodes.get(slot, ()):
            raise Refused("strike: that place is not struck in this slot (R)")
        book.may_replace_sign(node, self.seat, slot, binding)
        e = book.repe(slot, node)
        k = None if e is None else self.roster.key(e, self.seat)
        if k is None or not self._holds(k.encode()) or self.seat in self.roster.tombstoned:
            raise Silent(f"{self.seat}: not the replacement's key")
        return self.bsk_for(e)

    def _replacing_wire(self, w, nul, binding, node):

        P = self.P
        book = getattr(self.roster, "strike_book", None)
        if not (getattr(P, "strike", False) and getattr(P, "strike_verifier", False) and
                getattr(P, "strike_wire", False)) or book is None:
            raise Refused("strike: Params.strike_wire is off")
        ver = wire_verifier_places(P, self.roster, w)
        if type(node) is not str or node not in ver or self.seat in ver:
            raise Refused("strike: not a replacement for a verifier place of this wire")
        slot = strike_wire_slot(nul)
        if node not in book.struck_nodes.get(slot, ()):
            raise Refused("strike: that place is not struck in this slot (R)")
        book.may_replace_sign(node, self.seat, slot, binding)
        e = book.repe(slot, node)
        k = None if e is None else self.roster.key(e, self.seat)
        if k is None or not self._holds(k.encode()) or self.seat in self.roster.tombstoned:
            raise Silent(f"{self.seat}: not the replacement's key")
        return e

    def _vouch(self, cert, row):

        P, R, head, bd = self.P, self.roster, cert.spent_head(), cert.digest()
        other, slot = row is not None and row[0] != bd, vouch_key(head)
        v, told = self.mem.lookup(slot), self.mem.noted(H("notice", slot, bd)) if other else None
        if told is not None and v is not None and v[0] == bd:
            return [q.decode() for q in told]
        mine = ser(evidence_cert(P, R, cert))
        held = ser(evidence_cert(P, R, deser(row[3]), (self.seat, row[1], row[2]))) if other else None
        if v is None or v[0] != bd:
            why = vouch_proof(P, R, cert)
            if why:
                raise Refused("the paying transition is not shown to be accepted: " + why,
                              evidence=("conflict", held, mine) if other else None)
            v = self.mem.claim(slot, bd, lambda s: b"", mine)
            if v[0] == "conflict":
                self.mem.note(H("notice", slot, v[3], bd), v[4], mine)
                raise Refused("this seat vouched for another body of the paying head", evidence=("conflict", v[4], mine))
        elif other:
            mine = v[3] if v[3][:1] == b"{" else mine
        if not other:
            return None
        self.mem.note(H("notice", slot, bd), held, mine)
        return [held.decode(), mine.decode()]

    @own_queue
    def sign_ring(self, ring: dict, bodies: list, proofs: list, i: int, prev=None, for_node: str | None = None) -> dict:

        P = self.P
        if not getattr(P, "ring_settle", False):
            raise Refused("ring settlement is off")
        self.calls += 1
        if self.behavior != "honest":
            raise Silent(self.seat)
        try:
            ring, bodies, proofs, prev = copy.deepcopy((ring, bodies, proofs, prev))
            old = bodies[i]["old_head"]
            if type(i) is not int or not 0 <= i < len(ring["wires"]):
                raise Refused("no such wire in the ring")
        except Refused:
            raise
        except Exception:
            raise Refused("malformed request")
        if for_node is None:
            self._my_epoch_ok(old)
        places = ring_places(P, self.roster, old)
        if for_node is None and self.seat not in places:
            raise Refused("not an assigned place for this head")
        if new_form(P, self.roster, old):
            raise Refused("this head is spent in the one-request form")
        if getattr(P, "caught_close", False):
            caught_catch_up(P, self.roster, self)
            if payer_convicted(P, self.roster, old):
                raise Refused("the paying account is convicted (bad proof)")
            if caught_closed(P, self, old):
                raise Refused("the slot is closed: a caught payment")
        why = ring_prev_ok(P, self.roster, old, prev)
        if why:
            raise Refused(why)
        why = ringmod.check_ring(P, ring, bodies, proofs, self.roster.current(), age=self.roster.age)
        if why:
            raise Refused("ring refused: " + why)
        why = ring_key_epoch(P, self.roster, bodies)
        if why:
            raise Refused(why)
        if for_node is None and getattr(self.roster, "key_rotation", False):
            R = self.roster
            if R.age(key_epoch(P, R, bodies[i]), R.current()) != 0:
                raise Refused("a ring must name the present epoch")
        dg = ringmod.ring_digest(ring, bodies)
        if getattr(P, "ring_expiry", False) and dg.hex() in getattr(self.roster, "ring_expired", {}):
            raise Refused("the ring committee recorded this ring's expiry")
        self._ring_slot_open(old, dg)
        ke = self._ke(bodies[i])
        if for_node is not None:
            ke = self._replacing(old, places, dg, for_node, bodies[i], stage1=False)
        if getattr(P, "ring_stake", False):
            return self._claim_slot(old, dg, ring_slot_digest(P, self.roster, old, dg, places), ke=ke,
                                    lock=self._ring_lock(bodies[i]))
        return self._claim_slot(old, dg, ring_slot_digest(P, self.roster, old, dg, places), ke=ke)

    def _ring_lock(self, body: dict) -> tuple:

        P, R = self.P, self.roster
        rate = body_rate(P, R, body)
        if is_hidden(body):
            amount = band_stake(P, body, rate)
        else:
            amount = usd_up(sum(o["amount"] for o in body["outputs"]), rate)
            if P.fixes["full_value_at_risk"]:
                old = body["old_head"]
                ins = sum(f.get("amount", 0) for f in body.get("folds", []) if isinstance(f, dict) and _int(f.get("amount")))
                amount = usd_up(old["balance"] + old["fee_credit"] + ins, rate)
        return amount, body["new_head"]["epoch"] + P.fold_window

    def sign_lapse(self, pw: dict, now: int, for_node: str | None = None, body: dict | None = None, prev=None,
                   owner: dict | None = None) -> dict:

        P = self.P
        if not getattr(P, "ring_settle", False):
            raise Refused("ring settlement is off")
        if self.behavior != "honest":
            raise Silent(self.seat)
        try:
            pw = copy.deepcopy(pw)
            old = {"account": pw["account"], "index": pw["index"]}
            if not _int(pw["deadline"]) or not ringmod.past_deadline(P, pw, now, self.roster.age):
                raise Refused("the wire has not passed its deadline")
            fields = ringmod.wire_fields(pw)
        except Refused:
            raise
        except Exception:
            raise Refused("malformed request")
        head = pw.get("head")
        if not isinstance(head, dict) or head.get("account") != old["account"] or head.get("index") != old["index"]:
            raise Refused("the lapse must name the wire's head")
        if getattr(P, "lapse_head", False):
            return self._sign_lapse_head(pw, head, body, prev, for_node, owner)
        why = ringmod.wire_key_ok(P, pw, self.roster.current())
        if why:
            raise Refused(why)
        ke = lapse_key_epoch(P, self.roster, pw, head)
        places = ring_places(P, self.roster, head)
        dg = ringmod.lapse_digest(fields)
        if for_node is not None:
            if not getattr(P, "strike_lapse", False):
                raise Refused("strike: Params.strike_lapse is off")
            ke = self._replacing(head, places, dg, for_node, None, stage1=False)
            self._ring_slot_open(head, dg)
            return self._claim_slot(head, dg, ring_slot_digest(P, self.roster, head, dg, places), ke=ke)
        self._my_epoch_ok(head)
        if self.seat not in places:
            raise Refused("not an assigned place for this head")
        if ke is not None:
            self._sk(ke)
        self._ring_slot_open(head, dg)
        return self._claim_slot(head, dg, ring_slot_digest(P, self.roster, head, dg, places), ke=ke,
                                expired_ok=getattr(P, "ring_expiry", False))

    def _sign_lapse_head(self, pw: dict, head: dict, body, prev, for_node, owner) -> dict:

        P, R = self.P, self.roster
        if for_node is not None:
            raise Refused("strike: a lapse that names its new head is not struck (OPEN)")
        if getattr(R, "key_rotation", False) or P.hidden_amounts or ringmod.ring_hidden(P):
            raise Refused("a lapse that names its new head: open form without key rotation only (OPEN)")
        toll = pw.get("toll")
        if not _int(toll) or toll < fee_for(P, []):
            raise Refused("the wire names no posting toll it may (at least the fee of a body that pays nothing)")
        if not head_shape_ok(head):
            raise Refused("malformed request")
        self._my_epoch_ok(head)
        places = signer_places(P, R, head)
        if self.seat not in places:
            raise Refused("not an assigned place for this head")
        if new_form(P, R, head):
            raise Refused("this head is spent in the one-request form")
        why = ring_prev_ok(P, R, head, prev)
        if why:
            raise Refused(why)
        try:
            body = copy.deepcopy(body)
            e = check_epoch(P, R, head)
            extra = {"epoch": head["epoch"], "roster": R.digest(e), "places": H("places", canon(places)).hex()}
            want = ringmod.lapse_body(pw, head, R.current(), extra)
        except Exception:
            raise Refused("malformed request")
        if body != want:
            raise Refused("the body is not this wire's lapse (its head, its toll, the present epoch)")
        why = owner_auth_ok(P, Certificate(body, {}, [], None, None, None, owner))
        if why:
            raise Refused(why)
        why = Proof.check(P, body, [])
        if why:
            raise Refused("the lapse is refused: " + why)
        bd = body_digest(body)
        self._ring_slot_open(head, bd)
        return self._claim_slot(head, bd, bd, ke=self._ke(body))

    def _ring_slot_open(self, old: dict, dg: bytes) -> None:

        if getattr(self.P, "strike", False):
            book = getattr(self.roster, "strike_book", None)
            have = None if book is None else book.paid.get(head_digest(old))
            if have is not None and have != dg:
                raise Refused("strike: this head is recorded paid for another body (O)")

    def _claim_slot(self, old: dict, dg: bytes, sd: bytes, ke=None, lock=None, expired_ok: bool = False) -> dict:

        P = self.P
        mine = H("claim", old["account"], old["index"])
        with self.slock:
            if lock is not None:
                now = self.roster.current()
                held = self.open
                self.open = {k: v for k, v in self.open.items()
                             if self.roster.age(v[1] - P.fold_window, now, P.fixes["windows_in_time"]) <= P.fold_window}
                if len(self.open) < len(held) and P.fixes["open_durable"]:
                    self.mem.unlock([k for k in held if k not in self.open])
                row = self.mem.lookup(mine)
                if row is None and P.fixes["exposure_lock"] and not P.stake_epoch_cover and \
                        self.exposure(lock[0] - self.open.get(mine, (0, 0))[0]) > self.roster.stake.get(self.seat, 0):
                    raise Silent(f"{self.seat}: stake fully locked by open heads")
            r = self.mem.claim(mine, dg, lambda serial: self._sig(sd, serial, ke=ke), b"",
                               *(() if lock is None or not P.fixes["open_durable"] else (lock,)))
            if lock is not None and r[0] == "new":
                self.open[mine] = lock
            if r[0] == "conflict" and expired_ok and getattr(P, "ring_expiry", False) and \
                    r[3].hex() in getattr(self.roster, "ring_expired", {}):
                r = self.mem.reclaim(mine, r[3], dg, lambda serial: self._sig(sd, serial, ke=ke))
                if r[0] == "new":
                    self.open.pop(mine, None)
        if r[0] == "conflict":
            raise Refused("this head is already spent by another body", evidence=(r[3], r[1], r[2], r[4], self.seat))
        return {"serial": r[1], "sig": r[2].hex()}

    @own_coin
    def approve(self, fold, consumer: str, consumer_head: bytes, for_node: str | None = None) -> dict:

        self.calls += 1
        if self.behavior == "silent":
            raise Silent(self.seat)
        if self.behavior == "garbage":
            return {"seat": self.seat, "sig": "00" * 64}
        if self.behavior == "refuse":
            raise Refused("refused by test behavior")
        if self.behavior == "nosig":
            return {"seat": self.seat}
        P = self.P
        fold = fold_copy(P, fold)
        if fold["kind"] == "wire":
            w = fold["wire"]
            nul, item = wire_nullifier(w), H("wire-item", canon(w))
            msg, ke = approve_msg(nul, item, consumer, consumer_head), w.get("epoch")
            if self.behavior == "rotten":
                return {"seat": self.seat, "sig": self._sk(ke if _int(ke) else None).sign(msg).signature.hex()}
            why = consortium_check(self.roster, w, fold["quorum"])
            if why or w["payee"] != consumer:
                raise Refused(why or "wire not addressed to this account")
            if P.fixes["wire_both_signatures"] and P.stage1_floor is not None:
                if self.gf_wire is None:
                    raise Refused("this verifier cannot check the Guy Fawkes signatures")
                both = self.gf_wire(self.seat, w)
                why = consortium_check(self.roster, w, {s: x for s, x in fold["quorum"].items() if s in both})
                if why:
                    raise Refused("with both signatures checked, the " + why)
            why = recipient_auth_ok(P, fold, nul, consumer, consumer_head)
            if why:
                raise Refused(why)
            if for_node is not None:
                ke = self._replacing_wire(w, nul, consumer_head, for_node)
        else:
            if for_node is not None:
                raise Refused("strike: a replacement approves a wire's fold only")
            cert = fold["cert_obj"]
            nul = H("credit", cert.digest(), fold["out"]) if self.behavior == "rotten" else \
                credit_nullifier(cert, fold["out"], P)
            item = cert.digest()
            msg, ke = approve_msg(nul, item, consumer, consumer_head), self._ke(cert.body)
            if self.behavior == "rotten":
                return {"seat": self.seat, "sig": self._sk(ke).sign(msg).signature.hex()}
            if P.fixes["approve_own_place"] and P.fixes["verifiers_from_payer_head"]:
                self._my_epoch_ok(cert.spent_head())
                if self.seat not in verifier_places(P, self.roster, cert.spent_head()):
                    raise Refused("not a verifier of the paying head")
            from_ring = ring_origin(P, fold)
            if from_ring:
                why = ring_origin_ok(P, self.roster, fold)
                if why:
                    raise Refused("ring origin: " + why)
            else:

                rely = bool(getattr(P, "fold_rely", False)) and P.fixes["credit_own_acceptance"]
                light = rely and not self._fold_coin(cert, consumer, consumer_head)
                try:
                    self._check_transition(cert, claim=False, light=light)
                except Refused as x:
                    if rely and x.evidence is not None:
                        self.fold_found.append(x.evidence)
                    raise
            if not addressed_to(P, cert.body["outputs"][fold["out"]], consumer, fold):
                raise Refused("credit not addressed to this account")
            why = recipient_auth_ok(P, fold, nul, consumer, consumer_head)
            if why:
                raise Refused(why)
            if P.fixes["credit_wire_gate"] and not from_ring:
                why = wires_recorded(P, self.roster, cert)
                if why:
                    raise Refused(why)
            if P.fixes["credit_own_acceptance"] and not from_ring:
                why = acceptance_ok(P, self.roster, cert, check_wires=False)
                if why:
                    ev = self._double_evidence(cert) if getattr(P, "double_sign_burn", False) else None
                    raise Refused("the credit's own paying transition was never accepted: " + why, evidence=ev)
            self._claim_head(cert)
        if P.fixes["nullifier"] and not (fold["kind"] == "wire" and P.fixes["wire_once"]):

            r = self._claim_nul("nul", nul, fold, consumer, consumer_head, lambda s: b"")
            if r[0] == "conflict":
                raise Refused("credit already consumed")
        if self.behavior == "mislabel":
            return {"seat": "s99999", "sig": self._sk(ke).sign(msg).signature.hex()}
        return {"seat": self.seat, "sig": self._sk(ke).sign(msg).signature.hex()}

    def _fold_coin(self, cert, consumer: str, consumer_head: bytes) -> bool:

        key = getattr(self, "_coin_key", None)
        if key is None:
            key = self._coin_key = os.urandom(32)
        x = int.from_bytes(H("fold-coin", key, cert.digest(), consumer, consumer_head), "big")
        return x * self.P.v < int(float(self.P.fold_check_mean) * (1 << 256))

    def _dates_ok(self, cert):

        P, ne, now = self.P, cert.body["new_head"]["epoch"], self.roster.current()
        if P.fixes["verifier_burn_boundary"]:
            own = strike_epochs(P, self.roster, cert.body["old_head"], cert.digest(), cert.body)
            crossed = sum(1 for h in own if _int(h) and ne < h <= now) if _int(ne) else 0
            if not _int(ne) or not now - crossed - P.epoch_grace - P.fold_window <= ne <= now:
                raise Refused("the new head is not dated within the acceptance window")
            if any(ne < h <= now for h in self.roster.hard_epochs if h not in own):
                raise Refused("the new head is dated before a burn: it would draw burned seats")

    def _replacing_verifier(self, cert, node):

        P = self.P
        book = getattr(self.roster, "strike_book", None)
        if not (getattr(P, "strike", False) and getattr(P, "strike_verifier", False)) or book is None:
            raise Refused("strike: Params.strike_verifier is off")
        head = cert.spent_head()
        vps = verifier_places(P, self.roster, head)
        if type(node) is not str or node not in vps or self.seat in vps or \
                self.seat in signer_places(P, self.roster, head):
            raise Refused("strike: not a replacement for a verifier place of this head")
        slot = head_digest(head)
        if node not in book.struck_nodes.get(slot, ()):
            raise Refused("strike: that place is not struck in this slot (R)")
        prev = node
        if getattr(P, "restrike", False):
            from .strike import rep_links
            links = rep_links(P, book, slot, node)
            if not links or links[-1][0] != self.seat:
                raise Refused("strike: not the last replacement standing for that verifier place (R)")
            prev = links[-2][0] if len(links) > 1 else node
        book.may_replace_sign(prev, self.seat, slot, cert.digest())
        e = book.repe(slot, prev)
        k = None if e is None else self.roster.key(e, self.seat)
        if k is None or not self._holds(k.encode()) or self.seat in self.roster.tombstoned:
            raise Silent(f"{self.seat}: not the replacement's key")
        if stage1_applies(P, cert.body, self.roster):
            raise Refused("strike: stage one with a replacement is not built (OPEN)")
        return e

    def _check_transition(self, cert, claim=True, dates=False, own_epoch=True, light=False, carried=True, sample=None,
                          portion=None):

        P = self.P
        if own_epoch:
            self._my_epoch_ok(cert.spent_head())
        if dates:
            self._dates_ok(cert)
        why = cert_valid(P, self.roster, cert)
        if why:
            raise Refused("credit certificate: " + why)
        if carried:
            why = acceptance_ok(P, self.roster, cert.prev)
            if why:
                raise Refused("the predecessor was never accepted: " + why)
        why = lifetime_ok(P, self.roster, cert.body) or \
            evidence_lock_ok(P, self.roster, cert.body, cert.folds)
        if why:
            raise Refused(why)

        payer = cert.body["old_head"]
        if light or (P.vouch_k and P.vouch_checkers):

            if [fold_descriptor(f, P) for f in (cert.folds or [])] != cert.body["folds"]:
                raise Refused("the credit's fold evidence does not match its body",
                              evidence=("false-proof", ser(cert.light())))
            if claim:
                self._claim_head(cert)
            return
        if not carried:
            if [fold_descriptor(f, P) for f in (cert.folds or [])] != cert.body["folds"]:
                raise Refused("the credit's fold evidence does not match its body",
                              evidence=("false-proof", ser(cert.light())))
            if P.fixes["epoch_current"] and cert.body["new_head"]["epoch"] > self.roster.current():
                raise Refused("the credit's own fold fails: new head dated in a future epoch")
            if proof_fails_on_body(P, self.roster, cert.body):
                raise Refused("the credit's proof fails on its body", evidence=("false-proof", ser(cert.light())))
            if claim:
                self._claim_head(cert)
            return
        if getattr(P, "early_check", False) and portion is not None:
            why = self._proof_part_early(cert, sample, portion)
        else:
            why = self._proof_part(cert, sample)
        if why:
            raise Refused(why, evidence=("false-proof", ser(cert.light())))
        if claim:
            self._claim_head(cert)

    def _proof_part(self, cert, sample) -> str:

        P = self.P
        vals = recheck_folds(P, self.roster, cert)
        if isinstance(vals, str):
            return "the credit's own fold fails: " + vals
        if [fold_descriptor(f, P) for f in (cert.folds or [])] != cert.body["folds"]:
            return "the credit's fold evidence does not match its body"
        why = Proof.check(P, cert.body, vals, self.roster, self.batch.verify, sample)
        return "the credit's proof fails: " + why if why else ""

    def _proof_part_early(self, cert, sample, portion) -> str:

        P = self.P
        vals = recheck_folds(P, self.roster, cert)
        if isinstance(vals, str):
            return "the credit's own fold fails: " + vals
        if [fold_descriptor(f, P) for f in (cert.folds or [])] != cert.body["folds"]:
            return "the credit's fold evidence does not match its body"
        kept = self._early_take(cert, portion, vals)
        if kept is not None:
            return kept
        why = Proof.check(P, cert.body, vals, self.roster, self.batch.verify, sample)
        return "the credit's proof fails: " + why if why else ""

    @staticmethod
    def _fold_vals(P, req):

        out = []
        for f in (req.folds or []):
            if f["kind"] == "wire":
                out.append(f["wire"]["amount"])
            else:
                try:
                    out.append(credit_value(P, f, f["cert_obj"].body["outputs"][f["out"]]))
                except Refused:
                    out.append(-1)
        return out

    def _early_key(self, cert, portion: int) -> bytes:

        return H("early", cert.digest(), portion, self.roster.current())

    def passon_out_keep(self, bd: bytes, req) -> None:

        with _PASSON_LOCK:
            out = self.__dict__.setdefault("passon_out", {})
            out[bd] = req
            while len(out) > EARLY_MAX:
                out.pop(next(iter(out)))

    def passon_pull(self, bd: bytes):

        if self.behavior != "honest":
            return None
        with _PASSON_LOCK:
            return self.__dict__.get("passon_out", {}).get(bd)

    def passon_digest(self, sender, bd: bytes) -> bool:

        P = self.P
        if not getattr(P, "checker_passon", False) or self.behavior != "honest" or not isinstance(bd, bytes):
            return False
        k = bd.hex()
        if getattr(P, "passon_epoch", False):
            k = (k, self.roster.current())
        with _PASSON_LOCK:
            if k in self.__dict__.get("passon_seen", {}):
                return False
            pend = self.__dict__.setdefault("passon_pend", {})
            if bd in pend:
                pend[bd].append(sender)
                return False
            pend[bd] = []
        while True:
            req = sender.passon_pull(bd) if hasattr(sender, "passon_pull") else None
            with _PASSON_LOCK:
                self.roster.passon_pulls = getattr(self.roster, "passon_pulls", 0) + 1
                if req is None and pend.get(bd):
                    sender = pend[bd].pop(0)
                    continue
                pend.pop(bd, None)
            if req is None:
                return False
            return self.passon_take(req, bd)

    def passon_take(self, req, bd: bytes) -> bool:

        P = self.P
        if not getattr(P, "checker_passon", False) or self.behavior != "honest" or not isinstance(bd, bytes):
            return False
        k = bd.hex()
        tc = self.roster.current()
        te = take_epoch_of(P, self.roster, getattr(req, "body", None))
        if getattr(P, "passon_epoch", False):
            k = (k, tc)
        with _PASSON_LOCK:
            seen = self.__dict__.setdefault("passon_seen", {})
            if k in seen:
                return False
        try:
            if body_digest(req.body) != bd:
                return False
        except Exception:
            return False
        ev = threading.Event()
        with _PASSON_LOCK:
            if k in seen:
                return False
            seen[k] = True
            while len(seen) > EARLY_MAX:
                seen.pop(next(iter(seen)))

            self.roster.__dict__.setdefault("passon_flight", {}).setdefault(bd.hex(), []).append(ev)
        try:
            if self.precheck(req) is None:
                return False
            with _EARLY_LOCK:
                slot = self.__dict__.get("early_kept", {}).get(self._early_key(req, 0))
            if slot is None:
                return False
            slot[0].wait(P.passon_cap)
            if slot[1]:
                return record_objection(P, self.roster, req, self.seat,
                                        self._osign(bd, te))
            return False
        except Exception:
            return False
        finally:
            self.passon_done = getattr(self, "passon_done", 0) + 1
            ev.set()

    def precheck(self, req) -> "int | None":

        P = self.P
        if not getattr(P, "early_check", False) or self.behavior in ("rotten", "garbage", "silent"):
            return None
        try:
            if self.seat not in verifier_places(P, self.roster, req.spent_head()):
                return None
            if owner_auth_ok(P, req):
                return None
            if [fold_descriptor(f, P) for f in (req.folds or [])] != req.body["folds"]:
                return None
            vals = self._fold_vals(P, req)
            i, pos = 0, None
            key = self._early_key(req, i)
        except Exception:
            return None
        slot = [threading.Event(), None, vals]
        with _EARLY_LOCK:
            kept = self.__dict__.setdefault("early_kept", {})
            if key in kept:
                return i
            kept[key] = slot
            while len(kept) > EARLY_MAX:
                kept.pop(next(iter(kept)))
        try:
            why = Proof.check(P, req.body, vals, self.roster, self.batch.verify, pos)
            slot[1] = "the credit's proof fails: " + why if why else ""
        except Exception:
            slot[1] = None
        finally:
            slot[0].set()
        self.early_done = getattr(self, "early_done", 0) + 1
        return i

    def _early_take(self, cert, portion, vals=None) -> "str | None":

        try:
            key = self._early_key(cert, portion)
        except Exception:
            return None
        with _EARLY_LOCK:
            got = self.__dict__.get("early_kept", {}).pop(key, None)
        try:
            same = got is not None and got[2] == vals
        except Exception:
            same = False
        if not same:
            return None
        if not got[0].wait(self.P.call_timeout) or got[1] is None:
            return None
        self.early_used = getattr(self, "early_used", 0) + 1
        return got[1]

    def _double_evidence(self, cert):

        payer = cert.body["old_head"]
        row = self.mem.lookup(H("vhead", payer["account"], payer["index"]))
        if row is None or row[0] == cert.digest() or not row[3]:
            return None
        present_double(self.P, self.roster, row[3], cert, finder=self.seat)
        return ("conflict", row[3], ser(cert.light()))

    def _claim_head(self, cert):

        payer = cert.body["old_head"]
        r = self.mem.claim(H("vhead", payer["account"], payer["index"]), cert.digest(), lambda s: b"",
                           ser(cert.light()))
        if r[0] == "conflict":
            if getattr(self.P, "seed_resign", False):
                try:
                    same = seed_content(deser(r[4]).body) == seed_content(cert.body)
                except Exception:
                    same = False
                if same:
                    raise Refused("the payer's head is already accepted for this payment in another round")
            if self.P.payee_vouch:
                first = r[4]
                if first[:1] == b"{":
                    first = ser(evidence_cert(self.P, self.roster, deser(first)))
                self.mem.note(H("notice", vouch_key(payer), r[3], cert.digest()), first, ser(evidence_cert(self.P, self.roster, cert)))
            raise Refused("the payer's head is already spent by another body",
                          evidence=("conflict", r[4], ser(cert.light())))

    def _keep_totals(self, cert, rows):

        floor, body = open_floor(self.P, cert.body, self.roster), cert.body
        for seat, serial, t, te in rows:
            row = (t, te, floor, body, cert.sigs[seat]["sig"])
            if self.P.fixes["totals_sound"]:
                row += (cert.digest(),)
                vk = self.roster.key(key_epoch(self.P, self.roster, cert.body), seat).encode()
                was = self.total_keys.setdefault(seat, vk)
                if was != vk and self.roster.key_rotation:
                    if was.hex() in self.roster.key_chain(seat, vk.hex()):
                        self.total_keys[seat] = was = vk
                    elif vk.hex() in self.roster.key_chain(seat, was.hex()):
                        was = vk
                if was != vk:
                    self.total_past.append((seat, self.total_rows.pop(seat, {})))
                    self.total_keys[seat] = vk
            kept = self.total_rows.setdefault(seat, {})
            for o_serial, o in list(kept.items()):
                if totals_inconsistent((serial, t, te, floor) + row[5:], (o_serial,) + o[:3] + o[5:]):
                    self.confessions.append((seat, [(body, serial, row[4]), (o[3], o_serial, o[4])]))
            kept.setdefault(serial, row)

    def publish_totals(self, record: "TotalsRecord", epoch=None):

        for seat, kept in self.total_past + list(self.total_rows.items()):
            record.publish({seat: {sr: row for sr, row in kept.items() if epoch is None or row[1] == epoch}})

    @own_queue
    def accept(self, cert, for_node: str | None = None, redraw: int = 0, certall: bool = False, halt=None) -> dict:

        self.calls += 1
        if self.behavior == "silent":
            raise Silent(self.seat)
        te = take_epoch_of(self.P, self.roster, getattr(cert, "body", None))
        caught_catch_up(self.P, self.roster, self)
        if halt is not None:
            if halt[0].is_set():
                raise Stopped(f"{self.seat}: stopped at the quorum")
            halt[1].append(self.seat)
        size_ok(self.P, cert)
        if self.P.fixes["accept_snapshot"]:

            try:
                cert = deser(ser(cert))
            except Exception:
                raise Refused("malformed certificate")
        msg = accept_msg(cert.digest())
        ke = self._ke(cert.body)
        if self.behavior == "garbage":
            return {"seat": self.seat, "sig": "zz"}
        if getattr(self.P, "distinct_nodes", False) and for_node is None and self.behavior == "honest":
            first = self._double_seat(cert, ke)
            if first is not None:
                raise Refused(f"double seat: this node approves this payment under {first} only")
        prt = None
        if self.behavior != "rotten":
            P = self.P
            if for_node is not None:
                ke = self._replacing_verifier(cert, for_node)
            elif self.seat not in verifier_places(P, self.roster, cert.spent_head()):
                raise Refused("not a verifier of this head")
            if getattr(P, "strike", False):
                book = getattr(self.roster, "strike_book", None)
                have = None if book is None else book.paid.get(head_digest(cert.spent_head()))
                if have is not None and have != cert.digest():
                    raise Refused("strike: this head is recorded paid for another body (O)")
            if payer_convicted(P, self.roster, cert.spent_head()):
                raise Refused("the paying account is convicted (bad proof)")
            if caught_closed(P, self, cert.spent_head()):
                raise Refused("the slot is closed: a caught payment")
            if getattr(P, "early_check", False) and for_node is None:
                prt = 0
            if getattr(P, "pq_step_proof", False):
                from .recursive import hook
                why = hook.check(P, cert)
                if not why and getattr(P, "pq_by_account", False):
                    from . import pqaccount
                    why = pqaccount.check(P, cert, self.roster)
                if why:
                    raise Refused(why)
            try:
                self._check_transition(cert, claim=False, dates=True,
                                       own_epoch=for_node is None,
                                       light=False,
                                       carried=True,
                                       sample=None,
                                       portion=prt)
            except Refused as x:
                if isinstance(x.evidence, tuple) and x.evidence[:1] == ("false-proof",):
                    record_objection(P, self.roster, cert, self.seat,
                                     self._osign(cert.digest(), te))
                    convict_payer(P, self.roster, cert)
                    report_caught(P, self.roster, self.net, cert, self.seat)
                raise
            if P.fixes["accept_both_signatures"] and stage1_applies(P, cert.body, self.roster):
                if self.gf_check is None:
                    raise Refused("this verifier cannot check the Guy Fawkes signatures")
                both = set(valid_signers(P, self.roster, cert)) & set(self.gf_check(self.seat, cert))
                if len(both) < P.n:
                    raise Refused(f"only {len(both)} signers pass both signature checks of the {P.n} needed")
            if P.stated_totals:
                why, rows = totals_check(P, self.roster, cert)
                if why:
                    raise Refused(why)
                self._keep_totals(cert, rows)
            b = fold_binding(P, cert.spent_head(), binding_digest(cert.body))
            if P.fixes["abandonment"]:
                row = self.mem.lookup(H("fate", b))
                if row is not None and row[0] != b"accept":
                    raise Refused("this place has abandoned the transition")
            self._claim_head(cert)
            if P.fixes["abandonment"] and self.mem.claim(H("fate", b), b"accept", lambda s: b"")[0] == "conflict":
                raise Refused("this place has abandoned the transition")
            if getattr(P, "pq_step_proof", False):
                from .recursive import hook
                hook.commit(P, cert)
        out = {"seat": self.seat, "sig": acc_sign(self.P, self.roster, self._sk(ke), cert.digest())}
        if getattr(self.P, "tally_answer", False):
            hd = cert.spent_head()
            self.__dict__.setdefault("approved", {})[H("vhead", hd["account"], hd["index"])] = out["sig"]
        if self.P.audit_rate or self.P.hunt_rate:
            self.roster.audit_queue.setdefault(cert.digest(), cert)
        return out

def checker_double_seat(self, cert, ke: int) -> "str | None":

    try:
        vps = verifier_places(self.P, self.roster, cert.spent_head())
    except Refused:
        return None
    mine = node_key(self.roster, ke, self.seat)
    same = [x for x in vps if mine is not None and node_key(self.roster, ke, x) == mine]
    if self.seat not in same or same[0] == self.seat:
        return None
    with self.roster.lock:
        flags = self.roster.__dict__.setdefault("double_seats", {}).setdefault(cert.digest().hex(), [])
        if self.seat not in flags:
            flags.append(self.seat)
    return same[0]

Checker._double_seat = checker_double_seat

def seat_audit(checker, cert) -> list | None:

    if checker is None or checker.behavior != "honest":
        return None
    return audit_finding(checker.P, checker.roster, cert)

def recheck_folds(P, roster, cert, gf=False):

    folds, payer = cert.folds or [], cert.body["old_head"]
    if P.fixes["verifier_recheck_folds"] and len(folds) > P.max_fold:
        return "fold too large"
    if P.fixes["epoch_current"] and cert.body["new_head"]["epoch"] > roster.current():
        return "new head dated in a future epoch"
    vals, seen = [], set()
    for f in folds:
        w2, val, nul = check_fold(P, roster, f, payer["account"], payer, binding_digest(cert.body),
                                  at=cert.body["new_head"]["epoch"], gf=gf)
        if w2:
            return w2
        if P.fixes["verifier_recheck_folds"]:
            if nul in seen:
                return "one credit folded twice in one payment"
            seen.add(nul)
        vals.append(val)
    return vals

class Net:

    def __init__(self):
        self.checkers: dict = {}
        self.tenures: dict = {}
        self.remote_calls = False

    def add(self, c: Checker):
        self.checkers[c.seat] = c
        self.tenures.setdefault(c.seat, []).append(c)

    def query(self, seat: str, account: str, index: int, ask=None):
        c = self.checkers.get(seat)
        if c is None:
            return None
        try:
            return c.query(account, index, ask)
        except Silent:
            return None
        except Exception:
            if not c.P.fixes["skip_query_robust"]:
                raise
            return None

class SeatFault(Exception):

    def __init__(self, seat, cause):
        super().__init__(f"{seat}: {type(cause).__name__}")
        self.seat, self.cause = seat, cause

class DoubleSpendCaught(Exception):
    def __init__(self, why, evidence):
        super().__init__(why)
        self.evidence = evidence

_POOL = None
_POOL_LOCK = threading.Lock()

def fanout(P, fn, seats):

    global _POOL
    seats = list(seats)

    def one(s):
        try:
            return s, fn(s), None
        except Exception as x:
            return s, None, x
        except BaseException as x:
            if not P.fixes["seat_errors_contained"]:
                raise
            return s, None, SeatFault(s, x)
    deadline = P.fixes["call_deadline"]
    if not seats or (not deadline and (not P.fixes["parallel_calls"] or len(seats) < 2)):
        return [one(s) for s in seats]
    if deadline and not P.fixes["parallel_calls"]:
        return [_one_by_deadline(P, one, s) for s in seats]
    with _POOL_LOCK:
        if _POOL is None:
            from concurrent.futures import ThreadPoolExecutor
            _POOL = ThreadPoolExecutor(max_workers=96, thread_name_prefix="ecash2-call")
    if not deadline:
        return list(_POOL.map(one, seats))

    futs = [_call_thread(one, s) for s in seats]
    end = time.monotonic() + P.call_timeout
    out = []
    for s, f in zip(seats, futs):
        left = max(0.0, end - time.monotonic())
        out.append(f.result(left) if f.done() or f.wait(left) else (s, None, Silent(f"{s}: no reply in {P.call_timeout} s")))
    return out

_EARLY_LOCK = threading.Lock()
_EARLY_POOL = None
EARLY_MAX = 256
_ECHO_LOCK = threading.Lock()

_FWD_POOL = None
FWD_THREADS = 512
_FWD_LOCK = threading.Lock()

def forward_all(P, sends, remote: bool = True) -> int:

    global _FWD_POOL
    sends = list(sends)
    k = getattr(P, "echo_concurrent", 0)
    if k <= 0 or len(sends) < 2 or not remote:
        for f in sends:
            f()
        return len(sends)
    if _FWD_POOL is None:
        with _FWD_LOCK:
            if _FWD_POOL is None:
                from concurrent.futures import ThreadPoolExecutor
                _FWD_POOL = ThreadPoolExecutor(max_workers=FWD_THREADS, thread_name_prefix="ecash2-echo")
    lock, left, todo = threading.Lock(), [len(sends)], iter(sends)
    done = threading.Event()

    def go():
        with lock:
            f = next(todo, None)
        if f is not None:
            _FWD_POOL.submit(one, f)

    def one(f):
        try:
            f()
        except Exception:
            pass
        finally:
            with lock:
                left[0] -= 1
                last = left[0] == 0
            if last:
                done.set()
            else:
                go()
    for _ in range(min(k, len(sends))):
        go()
    done.wait(P.call_timeout)
    return len(sends)

class LateReplies:

    def __init__(self, q, pending, stopped, end):
        self.q, self.pending, self.stopped, self.end = q, set(pending), stopped, end

    def next(self):
        import queue
        if not self.pending:
            return None
        try:
            s, a, err, at = self.q.get(timeout=max(0.0, self.end - time.monotonic()))
        except queue.Empty:
            return None
        self.pending.discard(s)
        return s, a, err, max(0.0, at - self.stopped)

def fanout_grace(P, fn, seats, enough, handle):

    import queue
    seats = list(seats)
    q = queue.Queue()

    def one(s):
        try:
            r = (s, fn(s), None)
        except Exception as x:
            r = (s, None, x)
        except BaseException as x:
            if not P.fixes["seat_errors_contained"]:
                raise
            r = (s, None, SeatFault(s, x))
        q.put(r + (time.monotonic(),))
    for s in seats:
        threading.Thread(target=one, args=(s,), daemon=True, name="ecash2-call").start()
    end = time.monotonic() + P.call_timeout
    cutoff, seen = None, set()
    while len(seen) < len(seats):
        stop = end if cutoff is None else min(end, cutoff)
        left = stop - time.monotonic()
        if left <= 0:
            break
        try:
            s, a, err, _ = q.get(timeout=left)
        except queue.Empty:
            break
        seen.add(s)
        handle(s, a, err)
        if cutoff is None and enough():
            cutoff = time.monotonic() + P.stage1_grace
    stopped = time.monotonic()
    if cutoff is not None:
        for _ in range(q.qsize()):
            s, a, err, _at = q.get_nowait()
            seen.add(s)
            handle(s, a, err)
    late = [s for s in seats if s not in seen]
    for s in late:
        why = "before the payer had enough" if cutoff is not None else f"in {P.call_timeout} s"
        handle(s, None, Silent(f"{s}: no reply {why}"))
    return LateReplies(q, late, stopped, end)

class _Reply:

    def __init__(self, fn, s):
        self._ev, self._val = threading.Event(), None

        def go():
            self._val = fn(s)
            self._ev.set()
        threading.Thread(target=go, daemon=True, name="ecash2-call").start()

    def done(self):
        return self._ev.is_set()

    def wait(self, t):
        return self._ev.wait(t)

    def result(self, t=None):
        self._ev.wait(t)
        return self._val

def _call_thread(fn, s):
    return _Reply(fn, s)

def _one_by_deadline(P, one, s):
    f = _call_thread(one, s)
    return f.result() if f.wait(P.call_timeout) else (s, None, Silent(f"{s}: no reply in {P.call_timeout} s"))

def timed_call(P, fn, s):

    def one(_):
        try:
            return fn(), None
        except BaseException as x:
            return None, x
    f = _call_thread(one, s)
    if not f.wait(P.call_timeout):
        raise Silent(f"{s}: no reply in {P.call_timeout} s")
    v, x = f.result()
    if x is not None:
        if P.fixes["seat_errors_contained"] and not isinstance(x, Exception):
            raise SeatFault(s, x) from x
        raise x
    return v

def query_all(P, net, seats, account, index, ask=None):

    seats = list(seats)
    if not P.fixes["skip_query_deadline"]:
        return [(s, net.query(s, account, index, ask and ask(s))) for s in seats]

    def one(s):
        try:
            return net.query(s, account, index, ask and ask(s)), None
        except BaseException as x:
            return None, x
    futs = [_call_thread(one, s) for s in seats]
    end = time.monotonic() + P.query_timeout
    out = []
    for s, f in zip(seats, futs):
        if not (f.done() or f.wait(max(0.0, end - time.monotonic()))):
            out.append((s, None))
            continue
        v, x = f.result()
        if x is not None:
            if P.fixes["query_errors_contained"] and not isinstance(x, Exception):
                out.append((s, None))
                continue
            raise x
        out.append((s, v))
    return out

_DELIVER_STORE_LOCK = threading.Lock()

def _credit_key(fold):

    try:
        return (fold["cert_obj"].digest(), fold["out"]) if fold.get("kind") == "credit" else None
    except (AttributeError, KeyError, TypeError):
        return None

class Wallet:

    def __init__(self, P, roster, net, name: str, kind: str = "coin"):
        self.P, self.roster, self.net = P, roster, net

        if kind not in ("coin", "wire"):
            raise ValueError("an account's kind is coin or wire")
        self.kind = kind
        self.hidden = bool(P.hidden_amounts) and not (getattr(P, "hidden_tiers", False) and kind == "wire")
        self.owner = SigningKey.generate()
        self.hkey = hashsig.OwnerKey(P.ots_height, layers=P.ots_layers) if P.pq_owner else None
        self.account = (dual_account_of(self.owner.verify_key.encode(), self.hkey.account)
                        if self.hkey and getattr(P, "pq_owner_from", None) is not None else
                        self.hkey.account if self.hkey else account_of(self.owner.verify_key.encode())) \
            if (P.fixes["recipient_auth"] or P.fixes["owner_auth"]) else H("account", name, os.urandom(16)).hex()
        self.head = None
        if not P.fixes["beacon_after_fee"]:
            beacon = os.urandom(32).hex()
            roster.beacons[beacon] = self.account
            if getattr(roster, "beacon_info", None) is not None:
                roster.beacon_info[beacon] = (roster.current(), None)
            self.head = genesis_head(self.account, roster.current(), beacon, self.hidden)
        self.last = None
        self.inbox = []
        self.dmem = None
        self.skip_verifier_refusers = False
        self.evidence = []
        self.notices = {}
        if self.hidden:
            self.bal_open, self.fc_open = hidden.Opening(0, hidden.zk.ZERO), hidden.Opening(0, hidden.zk.ZERO)
            self._hbuilt = {}

        if self.hidden or (getattr(P, "hidden_tiers", False) and P.hidden_amounts):
            payees = getattr(roster, "payee_keys", None)
            if payees is None:
                payees = roster.payee_keys = {}
            payees[self.account] = self.owner.verify_key.encode()
            if P.pq_seal:
                payees[self.account] = (payees[self.account], hidden.kem_keys(self.owner._signing_key)[0])

    def opening_of(self, cert: Certificate, out_index: int):

        try:
            o = cert.body["outputs"][out_index]
        except (IndexError, TypeError, KeyError):
            return None
        return hidden.unseal(self.owner._signing_key, self.account, o, self.P.fixes["seal_kem_only"]) \
            if isinstance(o, dict) and "sealed" in o else None

    def mine(self, cert: Certificate, out_index: int) -> bool:
        o = cert.body["outputs"][out_index] if 0 <= out_index < len(cert.body.get("outputs", [])) else None
        if self.hidden or (getattr(self.P, "hidden_tiers", False) and isinstance(o, dict) and "sealed" in o):
            return self.opening_of(cert, out_index) is not None
        return cert.body["outputs"][out_index]["payee"] == self.account

    def claimed(self, fold):

        if not isinstance(fold, dict) or fold.get("kind") != "credit" or "claim" in fold:
            return fold
        if not self.hidden:

            o = fold["cert_obj"].body["outputs"][fold["out"]]
            if not (getattr(self.P, "hidden_tiers", False) and isinstance(o, dict) and "sealed" in o):
                return fold
            op = self.opening_of(fold["cert_obj"], fold["out"])
            return fold if op is None else dict(fold, claim=op[2].hex(),
                                                opening={"v": op[0], "r": op[1].to_le_bytes().hex()})
        op = self.opening_of(fold["cert_obj"], fold["out"])
        return fold if op is None else dict(fold, claim=op[2].hex())

    def balance(self) -> int:

        return self.bal_open.v if self.hidden else self.head["balance"]

    def rate(self, epoch=None) -> tuple:

        r = rate_at(self.P, self.roster, head_currency(self.roster, self.head),
                    self.roster.current() if epoch is None else epoch)
        if r is None:
            raise Refused("no posted rate for this account's currency")
        return r

    def build(self, outputs, folds, fee=None, new_fee_credit=None, keep_head=False, epoch=None, closing=False, due=None):

        if self.hidden:
            return self._build_hidden(outputs, folds, fee, new_fee_credit, epoch, closing, due)
        P, old, rate = self.P, self.head, self.rate(epoch)
        chain = getattr(P, "chain_seed", False)
        if getattr(P, "seed_table", False) and not chain and not old.get("genesis") and type(old.get("round")) is int:
            self.roster.slot_wait(old["round"] + 1)
        fee = fee_for(P, outputs, rate, self.hidden) if fee is None else fee
        descr = [fold_descriptor(f, P) for f in folds]
        cin = sum(d["amount"] for d in descr)
        moved = sum(o["amount"] for o in outputs)
        if old.get("genesis"):
            fc = units_up(P.open_fee, rate) if new_fee_credit is None else new_fee_credit
            bal = cin - moved - fee - fc
        else:
            from_credit = min(old["fee_credit"], fee)
            fc = old["fee_credit"] - from_credit if new_fee_credit is None else new_fee_credit
            bal = old["balance"] + cin - moved - (fee - from_credit)
        new = {"account": self.account, "index": old["index"] + 1, "balance": bal, "fee_credit": fc,
               "epoch": self.roster.current() if epoch is None else epoch, "beacon": old["beacon"]}
        if getattr(P, "seed_table", False) and not chain:
            new["round"] = self.roster.slot_round()
        places = named_signer_places(P, self.roster, old)
        body = {"old_head": old, "new_head": new, "outputs": outputs, "folds": descr, "fee": fee,
                "epoch": old["epoch"], "roster": self.roster.digest(old["epoch"]),
                "places": H("places", canon(places)).hex()}
        if P.third_band and moved > units_down(P.payment_cap, rate):
            body["due"] = self.due_time() if due is None else due
        if getattr(P, "pq_step_proof", False):
            from .recursive import hook
            hook.attach(self, body, folds)
        return Certificate(body, {}, [], self.last.light() if self.last else None, folds)

    def due_time(self) -> int:

        return int(self.roster.clock() + self.P.third_band_window)

    def _pq_part(self, folds, outputs):

        if not getattr(self.P, "pq_hidden_form", False):
            return None
        from .recursive import hook
        if getattr(self.P, "pq_by_account", False):
            from . import pqaccount

            def part(body, nbv, nfv):
                pqaccount.wallet_gate(self.P, self, body, folds)
                return hook.attach_hidden(self, body, folds, outputs, nbv, nfv)
            return part
        return lambda body, nbv, nfv: hook.attach_hidden(self, body, folds, outputs, nbv, nfv)

    def _toll_deal(self, e):

        if not toll_agg(self.P):
            return None
        seats = toll_committee(self.P, self.roster, e, toll_share(self.P, self.account))
        if not seats:
            raise Refused("no toll committee for this epoch")
        return [self.roster.toll_keys[s] for s in seats], min(self.P.toll_committee[1], len(seats))

    def _build_hidden(self, outputs, folds, fee, new_fee_credit, epoch, closing, due=None):

        P, old = self.P, self.head
        head_round = None
        if getattr(P, "seed_table", False) and not getattr(P, "chain_seed", False):
            if not old.get("genesis") and type(old.get("round")) is int:
                self.roster.slot_wait(old["round"] + 1)
            head_round = self.roster.slot_round()
        rate = self.rate(epoch)
        prof = hidden.in_units(hidden.PROFILES[P.profile], rate)
        if hidden_toll_min(P, rate) > prof.toll:
            prof = hidden.replace(prof, toll=hidden_toll_min(P, rate))
        large = P.third_band and sum(o["amount"] for o in outputs) > units_down(P.payment_cap, rate)
        if large:
            prof = hidden.in_units(hidden.LARGE, rate)
            due = self.due_time() if due is None else due
        tr = toll_rule(P, rate)
        if tr is None:
            fee = fee_for(P, outputs, rate, self.hidden) if fee is None else fee
        epoch = self.roster.current() if epoch is None else epoch

        info = getattr(self.roster, "beacon_info", {}).get(old.get("beacon"))
        auto_close = (not closing and P.fixes.get("account_lifetime") and info is not None
                      and max(epoch, old["epoch"]) > info[0] + P.lifetime)
        if auto_close:
            try:
                return self._build_hidden(outputs, folds, fee, new_fee_credit, epoch, True, due)
            except Refused:
                pass
        folds = [self.claimed(f) for f in folds]
        descr = [fold_descriptor(f, P) for f in folds]
        key = H("hbuild", canon({"head": old, "outs": outputs, "descr": descr, "fee": fee, "fc": new_fee_credit,
                                 "epoch": epoch, "closing": closing, **({"due": due} if large else {}),
                                 **({"round": head_round} if head_round is not None else {})})).hex()
        if key not in self._hbuilt:
            credits, wires, open_credits = [], [], []
            for f, d in zip(folds, descr):
                if d["kind"] == "wire":
                    wires.append((d["nul"], d["amount"]))
                elif "amount" in d:
                    open_credits.append((d["nul"], d["amount"]))
                else:
                    op = self.opening_of(f["cert_obj"], f["out"])
                    if op is None:
                        raise Refused("a credit this owner cannot open")
                    credits.append((d["nul"], d["c"], hidden.Opening(op[0], op[1])))
            keys = getattr(self.roster, "payee_keys", {})
            if any(o["payee"] not in keys for o in outputs):
                raise Refused("a payee with no key to seal its output to (hidden into open: hidden_tiers step 2)")
            pay = [(keys[o["payee"]], o["payee"], o["amount"]) for o in outputs]
            places = named_signer_places(P, self.roster, old)
            extra = {"epoch": old["epoch"], "roster": self.roster.digest(old["epoch"]),
                     "places": H("places", canon(places)).hex(), **({"due": due} if large else {})}
            try:
                body, proofs, nb, nf, oo = hidden.make_payment(prof, old, self.bal_open, self.fc_open, credits, wires,
                                                              pay, fee=fee, new_fc_value=new_fee_credit, extra=extra,
                                                              epoch=epoch, closing=closing,
                                                              fold_order=[d["nul"] for d in descr],
                                                              compact=P.compact_proofs, bal_bits=hidden_bits(P),
                                                              orders=[bytes.fromhex(o.get("order", "")) for o in outputs],
                                                              head_round=head_round, tcap=table_cap_units(P, rate),
                                                              open_credits=open_credits, toll_rule=tr, toll_deal=self._toll_deal(epoch),
                                                              pq_part=self._pq_part(folds, outputs))
            except hidden.zk.ZkError as e:
                raise Refused(f"cannot make the hidden proof: {e}")
            body["zk"] = proofs
            self._hbuilt[key] = (body, nb, nf)
            if getattr(self, "keep_openings", None) is not None:
                self.keep_openings[tuple(o["c"] for o in body["outputs"])] = oo
        body = self._hbuilt[key][0]
        return Certificate(body, {}, [], self.last.light() if self.last else None, folds)

    def authorize(self, fold, binding: bytes) -> dict:

        nul = wire_nullifier(fold["wire"]) if fold["kind"] == "wire" else \
            credit_nullifier(fold["cert_obj"], fold["out"], self.P)
        return dict(fold, auth=self.owner_sign(auth_msg(nul, self.account, binding)))

    def owner_sign(self, msg: bytes, value: int | None = None) -> dict:

        floor = getattr(self.P, "pq_owner_from", None)
        dual = self.hkey is not None and floor is not None
        if self.hkey is not None and (not dual or (value is not None and value >= floor)):
            try:
                a = {"ots": 1, "vk": self.hkey.vk.hex(), "sig": self.hkey.sign(msg).hex()}
            except ValueError as e:
                raise Refused(str(e))
            if dual:
                a["ed"] = self.owner.verify_key.encode().hex()
            return a
        a = {"vk": self.owner.verify_key.encode().hex(), "sig": self.owner.sign(msg).signature.hex()}
        if dual:
            a["pq"] = self.hkey.account
        return a

    def bind(self, outputs, folds, **kw) -> bytes:

        req = self.build(outputs, list(folds), **kw)
        if getattr(self.P, "fold_release", False):
            self.bound_body = req.body
        return fold_binding(self.P, self.head, binding_digest(req.body))

    def _keep_notice(self, pair, seat: str, cert):

        key, cap = (vouch_key(cert.spent_head()), seat), self.P.defense_entry_bytes
        try:
            a, b = (q if isinstance(q, (str, bytes)) and len(q) <= cap else None for q in pair)
            a, b = (q.encode() if isinstance(q, str) else q for q in (a, b))
            if max(len(a or b""), len(b or b"")) > cap:
                return
            if None in (a, b) or any(read_notice(self.P, self.roster, *q) for q in [self.notices.get(key)] if q):
                return
            ca, cb = deser(a), deser(b)
            if cert.digest() not in (ca.digest(), cb.digest()):
                return
            names = read_notice(self.P, self.roster, a, b)
            if names or (names is not None and key not in self.notices):
                a, b = ca, cb
                self.notices[key] = tuple(ser(evidence_cert(self.P, self.roster, q)) for q in (a, b))
        except Exception:
            return

    def consume_quorum(self, fold, binding: bytes = None) -> dict:

        P, r = self.P, self.roster
        cert = fold["cert_obj"]
        head = cert.spent_head()
        places = signer_places(P, r, head)
        e = check_epoch(P, r, head)
        ke = r.current() if bls_rotating(r) else None
        nul = credit_nullifier(cert, fold["out"], P)
        ch = binding if binding is not None else self.bind([], [fold])
        if "auth" not in fold:
            fold = self.authorize(fold, ch)
        carried = carried_releases(P, fold)
        es = r.current() if getattr(P, "sign_epoch", False) else None
        msg = consume_at(P, consume_msg(nul, self.account, ch, ke, carried_digest(carried)), es)
        got, skips, refusals = {}, 0, []
        self.single_checks = getattr(self, "single_checks", 0)
        it = iter(places)
        par = getattr(P, "fold_parallel", False) and P.fixes["parallel_calls"] and P.fixes["consume_deadline"] and \
            P.fixes["seat_errors_contained"]
        pending = []

        xs = {} if es is None else {"es": es}

        def asker(s):
            return (lambda: self.net.checkers[s].consume(fold, self.account, ch, **xs)) if ke is None else \
                (lambda: self.net.checkers[s].consume(fold, self.account, ch, ke, **xs))
        while True:
            while len(got) < P.n:
                if par and not pending:
                    batch = list(itertools.islice(it, P.n - len(got)))
                    pending = fanout(P, lambda s: asker(s)(), batch)
                if par:
                    s = pending[0][0] if pending else None
                else:
                    s = next(it, None)
                if s is None:
                    raise Stall(f"only {len(got)} consumption approvals of {P.n}")
                try:
                    if par:
                        _, a, err = pending.pop(0)
                        if err is not None:
                            if isinstance(err, BaseException) and not isinstance(err, Exception):
                                raise SeatFault(s, err)
                            raise err
                    else:
                        ask = asker(s)
                        a = timed_call(P, ask, s) if P.fixes["consume_deadline"] else ask()
                    if P.fixes["collect_past_refusals"] and not (isinstance(a, dict) and isinstance(a.get("sig"), str)):
                        raise Silent(s)
                    try:
                        got[s] = one_hex(a["sig"])
                    except ValueError:
                        got[s] = a["sig"]
                    if P.payee_vouch and "notice" in a:
                        self._keep_notice(a["notice"], s, cert)
                except Silent:
                    skips += 1
                except Refused as x:
                    if not P.fixes["collect_past_refusals"]:
                        if x.evidence is not None:
                            raise DoubleSpendCaught(x.why, x.evidence)
                        raise

                    skips += 1
                    if x.evidence is not None:
                        refusals.append((x.why, x.evidence))
                    if P.payee_vouch:
                        seen = getattr(x, "notice", None)
                        if seen is None and isinstance(x.evidence, tuple) and x.evidence[:1] == ("conflict",):
                            seen = x.evidence[1:]
                        if seen is not None:
                            self._keep_notice(seen, s, cert)
                except Exception:
                    if not P.fixes["collect_past_refusals"]:
                        raise
                    skips += 1
                if skips > P.m - P.n:
                    if refusals:
                        raise DoubleSpendCaught(refusals[0][0], refusals[0][1])
                    raise Stall(f"{skips} consumption places skipped; at most {P.m - P.n}")
            keys = [r.bls_key(e if ke is None else ke, s) for s in got]
            try:
                agg = bls.aggregate([bytes.fromhex(v) for v in got.values()])
                ok = None not in keys and bls.fast_aggregate_verify(keys, msg, agg)
            except bls.BadKey:
                ok = False
            except Exception:
                if not P.fixes["collect_checks_each_sig"]:
                    raise
                ok = False
            if ok:
                break
            for s in list(got):
                self.single_checks += 1
                k = r.bls_key(e if ke is None else ke, s)
                try:
                    good = k is not None and bls.verify(k, msg, bytes.fromhex(got[s]))
                except Exception:
                    if not P.fixes["collect_checks_each_sig"]:
                        raise
                    good = False
                if not good:
                    del got[s]
                    skips += 1
            if skips > P.m - P.n:
                raise Stall(f"{skips} consumption places skipped or bad; at most {P.m - P.n}")
        fold = dict(fold)
        fold["consume"] = {"signers": list(got), "agg": agg.hex(), "consumer": self.account, "consumer_head": ch.hex()}
        if carried:
            fold["consume"]["rel"] = carried
        if ke is not None:
            fold["consume"]["epoch"] = ke
        if es is not None:
            fold["consume"]["es"] = es
        return fold

    def all_approvals(self, folds, binding: bytes) -> list:

        folds = list(folds)
        if not (getattr(self.P, "fold_parallel", False) and self.P.fixes["parallel_calls"]) or len(folds) < 2 or \
                (self.P.pq_owner and getattr(self.P, "pq_owner_from", None) is None):

            return [self.approvals(f, binding) for f in folds]
        from concurrent.futures import ThreadPoolExecutor

        def one(f):
            try:
                return self.approvals(f, binding), None
            except BaseException as x:
                return None, x
        with ThreadPoolExecutor(max_workers=len(folds), thread_name_prefix="ecash2-fold") as ex:
            res = list(ex.map(one, folds))
        for _, x in res:
            if x is not None:
                raise x
        return [f for f, _ in res]

    def approvals(self, fold, binding: bytes = None) -> dict:

        P, r = self.P, self.roster
        binding = binding if binding is not None else self.bind([], [fold])
        fold = self.authorize(fold, binding)
        if fold["kind"] == "credit" and P.fixes["consume_quorum"]:
            fold = self.consume_quorum(fold, binding)
        return self.verifier_approvals(fold, binding)

    def verifier_approvals(self, fold, binding: bytes = None) -> dict:
        P, r = self.P, self.roster
        if not P.fixes["verifier_evidence_required"] and fold["kind"] == "credit":
            return dict(fold, approvals=[])
        if fold["kind"] == "wire":
            ver = wire_verifier_places(P, r, fold["wire"])
        else:
            payer_head = fold["cert_obj"].spent_head() if P.fixes["verifiers_from_payer_head"] else self.head
            ver = verifier_places(P, r, payer_head)
        binding = binding if binding is not None else self.bind([], [fold])
        if "auth" not in fold:
            fold = self.authorize(fold, binding)
        msg, e = approval_target(P, r, fold, self.account, binding)
        if fold["kind"] == "credit":
            e = key_epoch(P, r, fold["cert_obj"].body) if P.fixes["verifiers_from_payer_head"] else \
                check_epoch(P, r, payer_head)
        got, missing, why = [], 0, None
        replies = fanout(P, lambda s: self.net.checkers[s].approve(fold, self.account, binding), ver)
        for s, a, err in replies:
            try:
                if err is not None:
                    raise err
                r.key(e, s).verify(msg, bytes.fromhex(a["sig"]))
                got.append({"seat": s, "sig": one_hex(a["sig"])})
            except Silent:
                missing += 1
            except Refused as x:
                missing, why = missing + 1, x.why
                if x.evidence is not None:
                    self.evidence.append(x.evidence)
            except (BadSignatureError, ValueError, TypeError, KeyError, AttributeError):
                missing += 1
            except Exception:
                if not P.fixes["collector_contained"]:
                    raise
                missing += 1
            if missing > P.v - P.u:
                if why:
                    raise Refused(f"{missing} verifiers silent, refusing or invalid; at most {P.v - P.u}: {why}",
                                  evidence=self.evidence[-1] if self.evidence else None)
                raise Stall(f"{missing} verifiers silent or invalid; at most {P.v - P.u}")
        fold = dict(fold)
        fold["approvals"] = got
        return fold

    def abandon(self, body: dict, force=False, round_moved=False) -> dict:

        P, r = self.P, self.roster
        sent_ok = round_moved and getattr(P, "round_release", False)
        if not force and not sent_ok and body_digest(body) in getattr(self, "sent", set()):
            raise Refused("this transition was sent to signers: abandoning it would strand its head")
        binding = rel_binding(P, {"body": body})
        head = body["old_head"]
        owner = self.owner_sign(abandon_msg(binding))
        e, sigs = fate_key_epoch(P, r, body), {}
        by_signers = P.fixes["abandon_by_signers"]
        need = P.n if by_signers else P.u
        seats = signer_places(P, r, head) if by_signers else verifier_places(P, r, head)
        for s, a, err in fanout(P, lambda s: self.net.checkers[s].abandon(body, owner), seats):
            try:
                if err is not None:
                    raise err
                r.key(e, s).verify(abandon_msg(binding), bytes.fromhex(a["sig"]))
                sigs[s] = one_hex(a["sig"])
            except (Silent, Refused, BadSignatureError, ValueError, KeyError, TypeError):
                pass
            except Exception:
                if not P.fixes["collector_contained"]:
                    raise
        if len(sigs) < need:
            raise Stall(f"only {len(sigs)} abandonments of the {need} needed")
        return {"body": body, "sigs": sigs}

    def sign_owner(self, req: Certificate) -> Certificate:

        rels = carried_release_list(req) if getattr(self.P, "head_release_check", False) else []
        if rels:
            rd = releases_digest(rels)
            req.owner = dict(self.owner_sign(H("owner-spend-rel", body_digest(req.body), rd),
                                             pay_value(self.P, req.body, self.roster)), rd=rd.hex())
        else:
            req.owner = self.owner_sign(owner_msg(body_digest(req.body)), pay_value(self.P, req.body, self.roster))
        return req

    def collect(self, req: Certificate, avoid=(), skip_refusers=False) -> Certificate:
        try:
            if not getattr(self.P, "seed_resign", False):
                return self._collect_once(req, avoid, skip_refusers)
            return self._collect_resigning(req, avoid, skip_refusers)
        except Stall:
            if getattr(self.P, "fold_release", False):
                self.held_req = (req, getattr(self, "_asking", None))
            raise

    def _wait_on_table(self, outputs, folds):

        P = self.P
        asking = H("ask", canon({"o": outputs, "f": sorted(repr(_credit_key(f)) if _credit_key(f) else
                                                       canon(f.get("wire")).hex() if isinstance(f, dict) else repr(f)
                                                       for f in folds)})) if outputs is not None else None
        self._asking = asking
        held = getattr(self, "held_req", None)
        if held is not None:
            req, key = held
            req.skips.clear()
            self.waits = getattr(self, "waits", 0) + 1
            cert = self.collect(req)
            self.held_req = None
            self._send_tail(cert)
            if key is not None and key == asking:
                return cert
        last = self.last
        if P.fixes["predecessor_acceptance"] and last is not None and not last.accept and \
                not self.head.get("genesis"):
            self.accept_retries = getattr(self, "accept_retries", 0) + 1
            try:
                self.acceptance(last)
                self.accept_error = None
            except (Refused, Silent) as e:
                self.accept_error = getattr(e, "why", str(e))
        return None

    def _send_tail(self, cert: Certificate):
        self.advance(cert)
        if self.P.fixes["predecessor_acceptance"]:
            try:
                self.acceptance(cert)
                self.accept_error = None
            except (Refused, Silent) as e:
                self.accept_error = getattr(e, "why", str(e))

    def _collect_resigning(self, req: Certificate, avoid=(), skip_refusers=False) -> Certificate:

        try:
            return self._collect_once(req, avoid, skip_refusers)
        except (Stall, Refused):
            r, now = req.body["new_head"].get("round"), self.roster.slot_round()
            if type(r) is not int or r >= now or req.body.get("folds") or is_hidden(req.body):
                raise
        body = json.loads(canon(req.body))
        body["new_head"]["round"] = now
        self.resigns = getattr(self, "resigns", 0) + 1
        return self._collect_once(Certificate(body, {}, [], req.prev, req.folds), avoid, skip_refusers)

    def _collect_once(self, req: Certificate, avoid=(), skip_refusers=False) -> Certificate:
        P = self.P
        if req.owner is None:
            self.sign_owner(req)
        self.sent = getattr(self, "sent", set()) | {body_digest(req.body)}
        places = signer_places(P, self.roster, req.body["old_head"])
        refusals = []
        self._late = None
        stage1 = stage1_applies(P, req.body, self.roster)
        ask_all = stage1 and P.stage1_ask_all
        stop_q = P.stop_at_quorum and P.fixes["parallel_calls"]
        ask_all = ask_all or stop_q
        halt = threading.Event()
        self.sign_work = []
        K = vouch_need(P) if getattr(P, "vouch_k", None) else 0
        win = vouch_window(P, places) if K else []

        def vouch_of(s, a):

            try:
                v = one_hex(a["vouch"])
                self.roster.key(key_epoch(P, self.roster, req.body), s).verify(vouch_msg(body_digest(req.body), s),
                                                                               bytes.fromhex(v))
                return v
            except Exception:
                return None

        def vouched() -> int:
            return sum(1 for x in req.sigs.values() if isinstance(x, dict) and "vouch" in x)

        def ask(s, snap, v):
            c = self.net.checkers[s]
            if halt.is_set():
                raise Silent(f"{s}: stopped at the quorum")
            return c.sign(snap, vouch=True) if v else c.sign(snap)

        def take(s, a, err):

            try:
                if err is not None:
                    if P.fixes["collect_minimal"] and isinstance(err, DoubleSpendCaught):

                        err = Refused(str(err), evidence=getattr(err, "evidence", None))
                    raise err
                if P.fixes["collect_signs_checked"] and not entry_valid(P, self.roster, req, s, a):
                    raise Silent(s)
                if stage1 and not gfc_ok(a):
                    raise Refused(f"{s}: no Guy Fawkes commitment with its signature")
                v = vouch_of(s, a) if K and s in win and isinstance(a, dict) and "vouch" in a else None
                if P.fixes["collect_minimal"]:
                    a = {"serial": a["serial"], "sig": one_hex(a["sig"])} | (
                        {"gfc": {k: a["gfc"][k] for k in ("i", "c", "r")}} if stage1 else {}) | (
                        {"link": a["link"]} if getattr(P, "chain_seed", False) and isinstance(a.get("link"), str)
                        and len(a["link"]) <= 192 else {})

                if K:
                    a = {k: x for k, x in a.items() if k != "vouch"} | ({"vouch": v} if v else {})
                req.sigs[s] = a
            except Silent:
                req.skips.append(s)
            except Refused as e:
                if P.fixes["collect_signs_checked"] and not skip_refusers:
                    if e.evidence is not None and head_evidence_ok(P, self.roster, e.evidence, req):
                        raise DoubleSpendCaught(e.why, e.evidence)
                    req.skips.append(s)
                    refusals.append(e)
                else:
                    if e.evidence is not None and not skip_refusers:
                        raise DoubleSpendCaught(e.why, e.evidence)
                    if not skip_refusers:
                        raise
                    req.skips.append(s)
            except DoubleSpendCaught:
                raise
            except Exception:
                if not P.fixes["collect_signs_checked"]:
                    raise
                req.skips.append(s)

        def capped():
            if P.fixes["skip_cap"] and len(req.skips) > P.m - P.n:
                _refusal_raise(refusals)
                raise Stall(f"{len(req.skips)} places skipped; at most {P.m - P.n}")

        if P.fixes["parallel_calls"]:

            todo = [s for s in places if s not in req.sigs]
            while len(req.sigs) < P.n and todo:
                batch, vset = [], set()
                while todo and (ask_all or len(batch) < P.n - len(req.sigs)):
                    s = todo.pop(0)
                    if s in avoid:
                        req.skips.append(s)
                        capped()
                        continue
                    if K and s in win and vouched() + len(vset) < K:
                        vset.add(s)
                    batch.append(s)
                if not batch:
                    break
                snap = Certificate(req.body, dict(req.sigs), list(req.skips), req.prev, req.folds, req.accept,
                                   req.owner, req.releases)
                if stop_q:
                    snap.halt = (halt, self.sign_work)
                if ask_all and P.stage1_grace is not None:

                    def handle(s, a, err):
                        take(s, a, err)
                        capped()
                    late = fanout_grace(P, lambda s: ask(s, snap, s in vset), batch,
                                        lambda: len(req.sigs) >= P.n, handle)
                    if stop_q and not stage1:
                        halt.set()
                    else:
                        self._late = (req, take, late)
                else:
                    for s, a, err in fanout(P, lambda s: ask(s, snap, s in vset), batch):
                        take(s, a, err)
                        capped()
        else:
            for s in places:
                if len(req.sigs) >= P.n:
                    break
                if s in req.sigs:
                    continue
                if s in avoid:
                    req.skips.append(s)
                    capped()
                    continue
                try:
                    a, err = ask(s, req, K and s in win and vouched() < K), None
                except Exception as x:
                    a, err = None, x
                take(s, a, err)
                capped()
        if K and len(req.sigs) >= P.n and vouched() < K:

            for s in win:
                if vouched() >= K:
                    break
                x = req.sigs.get(s)
                if s in avoid or (isinstance(x, dict) and "vouch" in x) or (x is None and s in req.skips):
                    continue
                snap = Certificate(req.body, dict(req.sigs), list(req.skips), req.prev, req.folds, req.accept,
                                   req.owner, req.releases)
                try:
                    a, err = ask(s, snap, True), None
                except Exception as e:
                    a, err = None, e
                if x is None:
                    take(s, a, err)
                    capped()
                elif err is None and isinstance(a, dict) and "vouch" in a:
                    v = vouch_of(s, a)
                    if v:
                        req.sigs[s] = dict(x, vouch=v)
        if len(req.sigs) < P.n:
            _refusal_raise(refusals)
            raise Stall(f"only {len(req.sigs)} signatures of {P.n}")
        if K and vouched() < K:
            _refusal_raise(refusals)
            raise Stall(f"only {vouched()} vouches of {K}")
        return req

    def recommit(self, cert: Certificate) -> int:

        got = 0
        for s, g, err in fanout(self.P, lambda s: self.net.checkers[s].recommit(cert.body), sorted(cert.sigs)):
            if err is None and gfc_ok({"gfc": g}):
                cert.sigs[s] = dict(cert.sigs[s], gfc={k: g[k] for k in ("i", "c", "r")})
                got += 1
        return got

    def use_spares(self, cert: Certificate, want: int) -> dict:

        added = {}
        if getattr(self, "_late", None) is None or self._late[0] is not cert:
            return added
        _, take, late = self._late
        while len(added) < want:
            r = late.next()
            if r is None:
                break
            s, a, err, at = r
            while s in cert.skips:
                cert.skips.remove(s)
            take(s, a, err)
            if s in cert.sigs:
                added[s] = at
        return added

    def fits(self, outputs, folds) -> list:

        carried = (outputs, self.last.light() if self.last is not None else None)

        half = self.P.request_bytes // 2
        try:
            size_ok(self.P, folds, *carried, most=half)
        except Refused:
            folds = [dict(f, cert_obj=tidy(f["cert_obj"])) if isinstance(f, dict) and isinstance(f.get("cert_obj"), Certificate) else f
                     for f in folds]
            size_ok(self.P, folds, *carried, most=half)
        if outputs and folds:
            try:
                size_ok(self.P, folds, most=min(half, self.P.forward_bytes))
            except Refused:
                raise Refused("these credits carry too much history to pass on: take them in first, with a payment to nobody")
        return folds

    def pay(self, outputs, folds=(), avoid=(), skip_refusers=False, ready=False, **kw) -> Certificate:
        kw.setdefault("epoch", self.roster.current())
        if getattr(self.P, "fold_release", False) and not ready:
            done = self._wait_on_table(outputs, list(folds))
            if done is not None:
                return done
            return self._pay_releasing(outputs, folds, avoid, skip_refusers, kw)
        if self.P.third_band:
            kw.setdefault("due", self.due_time())
        folds = [self.claimed(f) for f in folds]
        if not ready:

            folds = self.fits(outputs, folds)
            binding = self.bind(outputs, folds, **kw)
            if any(isinstance(f, dict) and f.get("releases") for f in folds):
                body = self.build(outputs, list(folds), **kw).body
                folds = [dict(f, release_body=body) if f.get("releases") else f for f in folds]
            folds = self.all_approvals(folds, binding)
        req = self.build(outputs, folds, **kw)
        self._early_hand(req)
        self._pq_start(req)
        cert = self.collect(req, avoid, skip_refusers)
        self.advance(cert)
        self._pq_join(cert)
        if self.P.fixes["predecessor_acceptance"]:
            try:
                self.acceptance(cert)
            except (Refused, Silent) as e:
                self.accept_error = getattr(e, "why", str(e))
        return cert

    def _pay_releasing(self, outputs, folds, avoid, skip_refusers, kw) -> Certificate:

        P, folds0, tries = self.P, list(folds), 0
        held = getattr(self, "held_bindings", {})
        held_sent = getattr(self, "held_sent", {})
        keep = getattr(P, "release_keep_sent", False)
        for i, f in enumerate(folds0):
            k = _credit_key(f)
            if k is not None and k in held:
                rels, body = held[k] if keep else held.pop(k)
                rel = self.abandon(body)
                held.pop(k, None)
                self.fold_releases = getattr(self, "fold_releases", 0) + 1
                folds0[i] = dict(f, releases=list(rels) + [rel])
            elif k is not None and k in held_sent:
                rels, body = held_sent[k]
                rel = self.abandon(body, round_moved=True)
                held_sent.pop(k, None)
                self.round_releases = getattr(self, "round_releases", []) + [
                    {"head": body["old_head"].get("index"), "round": body["new_head"].get("round"),
                     "sigs": len(rel["sigs"]), "kept": True}]
                folds0[i] = dict(f, releases=list(rels) + [rel])
        while True:
            self.bound_body = None
            folds = [self.claimed(f) for f in folds0]
            folds = self.fits(outputs, folds)
            binding = self.bind(outputs, folds, **kw)
            bound = self.bound_body
            if any(isinstance(f, dict) and f.get("releases") for f in folds):
                folds = [dict(f, release_body=bound) if f.get("releases") else f for f in folds]
            folds = self.all_approvals(folds, binding)
            req = self.build(outputs, folds, **kw)
            credits = [i for i, f in enumerate(folds0) if isinstance(f, dict) and f.get("kind") == "credit"]
            moved = bound is not None and credits and \
                req.body["new_head"].get("round") != bound["new_head"].get("round")
            if not moved:
                if not getattr(P, "round_release", False):
                    return self._send(req, avoid, skip_refusers)
                try:
                    return self._send(req, avoid, skip_refusers)
                except Refused as e:
                    whys = [str(getattr(e, "why", e))]
                    if getattr(P, "release_all_refusals", False):
                        whys += [str(w) for w in (getattr(e, "whys", None) or [])]
                    if not any("current round" in w for w in whys) or req.sigs:
                        raise
                    if tries >= FOLD_RELEASE_TRIES:
                        if not (getattr(P, "release_keep_sent", False) and credits):
                            raise
                        self.held_sent = held_sent
                        for i in credits:
                            held_sent[_credit_key(folds0[i])] = (list(folds0[i].get("releases") or []), req.body)
                        raise Stall(f"the round moved on {tries + 1} sent bodies; the wallet keeps the last, unsigned, "
                                    f"and asks for its release at the next payment of these credits")
                tries += 1
                try:
                    rel = self.abandon(req.body, round_moved=True)
                except Stall:
                    if keep and credits:
                        self.held_sent = held_sent
                        for i in credits:
                            held_sent[_credit_key(folds0[i])] = (list(folds0[i].get("releases") or []), req.body)
                    raise
                self.round_releases = getattr(self, "round_releases", []) + [
                    {"head": req.body["old_head"].get("index"), "round": req.body["new_head"].get("round"),
                     "sigs": len(rel["sigs"])}]
                folds0 = [dict(f, releases=list(f.get("releases") or []) + [rel]) if i in credits else f
                          for i, f in enumerate(folds0)]
                continue
            tries += 1
            if tries > FOLD_RELEASE_TRIES:
                self.held_bindings = held
                for i in credits:
                    held[_credit_key(folds0[i])] = (list(folds0[i].get("releases") or []), bound)
                raise Stall(f"the round moved between binding and body {tries} times; the wallet keeps the bound "
                            f"body and asks for its release at the next payment of these credits")
            try:
                rel = self.abandon(bound)
            except Stall:
                if keep:
                    self.held_bindings = held
                    for i in credits:
                        held[_credit_key(folds0[i])] = (list(folds0[i].get("releases") or []), bound)
                raise
            self.fold_releases = getattr(self, "fold_releases", 0) + 1
            folds0 = [dict(f, releases=list(f.get("releases") or []) + [rel]) if i in credits else f
                      for i, f in enumerate(folds0)]

    def _pq_start(self, req: Certificate) -> None:

        if getattr(self.P, "pq_step_proof", False):
            from .recursive import hook
            hook.start(self, req)

    def _pq_join(self, cert: Certificate) -> None:

        if getattr(self.P, "pq_step_proof", False):
            from .recursive import hook
            hook.join(self, cert)

    def _early_hand(self, req: Certificate) -> None:

        if not getattr(self.P, "early_check", False):
            return
        if req.owner is None:
            self.sign_owner(req)
        global _EARLY_POOL
        with _EARLY_LOCK:
            if _EARLY_POOL is None:
                from concurrent.futures import ThreadPoolExecutor
                _EARLY_POOL = ThreadPoolExecutor(max_workers=96, thread_name_prefix="ecash2-early")
        try:
            vps = verifier_places(self.P, self.roster, req.spent_head())
        except Exception:
            return
        for s in vps:
            c = self.net.checkers.get(s) if hasattr(self.net.checkers, "get") else None
            f = getattr(c, "precheck", None)
            if f is not None:
                _EARLY_POOL.submit(f, req)

    def _send(self, req: Certificate, avoid=(), skip_refusers=False) -> Certificate:

        self._early_hand(req)
        self._pq_start(req)
        cert = self.collect(req, avoid, skip_refusers)
        self.advance(cert)
        self._pq_join(cert)
        if self.P.fixes["predecessor_acceptance"]:
            try:
                self.acceptance(cert)
            except (Refused, Silent) as e:
                self.accept_error = getattr(e, "why", str(e))
        return cert

    def acceptance(self, cert: Certificate, avoid=()) -> Certificate:

        if getattr(self.P, "stop_checkers", False) and self.P.fixes["parallel_calls"]:
            return self._stop_acceptance(cert, avoid)
        return self._acceptance_judge(cert, avoid, None)

    def _stop_acceptance(self, cert: Certificate, avoid=()) -> Certificate:

        P, r = self.P, self.roster
        vps = verifier_places(P, r, cert.spent_head())
        ask = [s for s in vps if s not in avoid]
        e = key_epoch(P, r, cert.body)
        halt, self.accept_work, seen = threading.Event(), [], {}

        def handle(s, a, err):
            seen[s] = (a, err)

        def enough() -> bool:
            ok = [s for s, (a, err) in seen.items() if err is None and isinstance(a, dict) and isinstance(a.get("sig"), str)]
            if len(ok) < P.u:
                return False
            if getattr(P, "distinct_nodes", False) and node_count(r, e, ok) < P.u:
                return False
            return True
        late = fanout_grace(P, lambda s: self.net.checkers[s].accept(cert, halt=(halt, self.accept_work)), ask,
                            enough, handle)
        halt.set()
        first = dict(seen)
        stopped = [s for s in ask if isinstance(first.get(s, (None, None))[1], Stopped)]
        self.accept_stopped = len(stopped)
        n_ev = len(self.evidence)
        try:
            return self._acceptance_judge(cert, avoid, {s: first.get(s, (None, Silent(s))) for s in ask})
        except Refused:
            if not stopped and not late.pending:
                raise
        del self.evidence[n_ev:]
        self.accept_second = getattr(self, "accept_second", 0) + 1
        more = {}
        while True:
            x = late.next()
            if x is None:
                break
            more[x[0]] = (x[1], x[2])
        redo = stopped + [s for s, (a, err) in more.items() if isinstance(err, Stopped)]
        for s in redo:
            more.pop(s, None)
        more.update({s: (a, err) for s, a, err in fanout(P, lambda s: self.net.checkers[s].accept(cert), redo)})
        return self._acceptance_judge(cert, avoid, {s: more[s] if s in more else first.get(s, (None, Silent(s)))
                                                    for s in ask})

    def _acceptance_judge(self, cert: Certificate, avoid, replies) -> Certificate:

        P, got, missing, why = self.P, {}, 0, None
        head = cert.spent_head()
        e, msg = key_epoch(P, self.roster, cert.body), accept_msg(cert.digest())
        vps = verifier_places(P, self.roster, head)
        if replies is None:
            replies = {s: (a, err) for s, a, err in
                       fanout(P, lambda s: self.net.checkers[s].accept(cert), [s for s in vps if s not in avoid])}
        for s in vps:
            if s in avoid:
                missing += 1
            else:
                try:
                    a, err = replies[s]
                    if err is not None:
                        raise err
                    sig = a["sig"]
                    self.roster.key(e, s).verify(*acc_pair(P, self.roster, cert.body, cert.digest(), sig))
                    got[s] = one_hex(sig)
                except Silent:
                    missing += 1
                except Refused as x:
                    missing, why = missing + 1, x.why
                    if x.evidence is not None:
                        self.evidence.append(x.evidence)
                except (BadSignatureError, ValueError, TypeError, KeyError, AttributeError):
                    missing += 1
                except Exception:
                    if not P.fixes["collector_contained"]:
                        raise
                    missing += 1
            if missing > P.v - P.u:
                raise Refused(f"{missing} verifiers silent, refusing or invalid; at most {P.v - P.u}"
                              + (f": {why}" if why else ""), evidence=self.evidence[-1] if self.evidence else None)
        if getattr(P, "distinct_nodes", False) and node_count(self.roster, e, [s for s in got if s in vps]) < P.u:
            raise Refused(f"only {node_count(self.roster, e, [s for s in got if s in vps])} distinct nodes approved of "
                          f"the {P.u} needed", evidence=self.evidence[-1] if self.evidence else None)
        passon_settle(P, self.roster, cert)
        if objected(P, self.roster, cert):
            raise Refused("a checker's refusal of this payment holds: it is stopped",
                          evidence=self.evidence[-1] if self.evidence else None)
        cert.accept = got
        if any(d["kind"] == "wire" for d in cert.body["folds"]):
            why = self.roster.record_wires(self.P, cert)
            if why:
                raise Refused(why)
        if P.audit_rate or P.hunt_rate:
            self.roster.audit_queue[cert.digest()] = cert
        return cert

    def deliver_early(self, cert: Certificate, out_index: int, price: int | None = None) -> str:

        P, r = self.P, self.roster
        cert = cert_copy(P, cert)
        why = cert_valid(P, r, cert) or acceptance_ok(P, r, cert.prev)
        if why:
            raise Refused("payee's check: " + why)
        if P.fixes["output_index"] and not out_index_ok(cert, out_index):
            raise Refused("payee's check: output index not an exact integer in range")
        if not self.mine(cert, out_index):
            raise Refused("payee's check: not addressed here")
        if P.fixes["deliver_currency"] and P.fixes["currency_match"]:
            mine = None if self.head is None else head_currency(r, self.head)
            if head_currency(r, cert.spent_head()) != mine:
                raise Refused(f"payee's check: a credit in {head_currency(r, cert.spent_head())} cannot be folded into "
                              f"this account, held in {mine}")
        if P.fixes["deliver_price"]:
            if not _int(price) or price <= 0:
                raise Refused("payee's check: no price to set the credit against")
            o = cert.body["outputs"][out_index]
            got = self.opening_of(cert, out_index)[0] if "sealed" in o else o["amount"]
            if got < price:
                raise Refused(f"payee's check: the credit is worth {got}, less than the price of {price}")
        if P.fixes["deliver_wires_recorded"]:
            why = wires_recorded(P, r, cert)
            if why:
                raise Refused("payee's check: " + why)
        vals = recheck_folds(P, r, cert)
        if isinstance(vals, str):
            raise Refused("payee's check: the payer's fold fails: " + vals)
        if [fold_descriptor(f, P) for f in (cert.folds or [])] != cert.body["folds"]:
            raise Refused("payee's check: fold evidence does not match the body")
        why = Proof.check(P, cert.body, vals, r)
        if why:
            raise Refused("payee's check: proof fails: " + why)
        if r.age(cert.body["new_head"]["epoch"], r.current(), P.fixes["windows_in_time"]) > P.fold_window:
            raise Refused("payee's check: past the acceptance deadline")
        if not due_open(P, r, cert.body):
            raise Refused("payee's check: past the third band's due time")
        why = credit_life_ok(P, r, cert.body["old_head"]["beacon"], cert.body["new_head"]["epoch"])
        if why:
            raise Refused("payee's check: " + why)
        if getattr(P, "payee_lifetime", False):
            why = lifetime_ok(P, r, cert.body) or evidence_lock_ok(P, r, cert.body, cert.folds)
            if why:
                raise Refused("payee's check: " + why)
        if P.fixes["deliver_foldable"] and P.fixes["depth_one_rule"] and \
                not nest_ok({"kind": "credit", "cert_obj": cert, "out": out_index}, P.fold_depth):
            raise Refused(f"payee's check: the credit nests deeper than {P.fold_depth} levels, so it cannot be folded")
        if P.fixes["deliver_foldable"]:
            try:
                size_ok(P, tidy(cert), self.last.light() if self.last is not None else None, most=P.request_bytes // 2)
            except Refused:
                raise Refused("payee's check: the credit carries too much history, so it cannot be folded")
        if P.fixes["deliver_store_once"]:
            with _DELIVER_STORE_LOCK:
                if self.dmem is None:
                    import tempfile
                    self.dmem = Memory(os.path.join(tempfile.mkdtemp(), "deliveries.db"))
        elif self.dmem is None:
            import tempfile
            self.dmem = Memory(os.path.join(tempfile.mkdtemp(), "deliveries.db"))
        store = self.dmem
        if P.fixes["delivered_no_abandon"]:
            head = cert.body["old_head"]
            by_signers = P.fixes["abandon_by_signers"]
            places = signer_places(P, r, head) if by_signers else verifier_places(P, r, head)
            need = len(places) - (P.n if by_signers else P.u) + 1
            acks = 0
            for s, a, err in fanout(P, lambda s: self.net.checkers[s].note_delivery(cert), places):
                if err is None and isinstance(a, dict) and a.get("ok") is True:
                    acks += 1
            if acks < need:
                raise Refused(f"payee's check: only {acks} places recorded the delivery, {need} needed to rule out "
                              "abandonment")
        nul = credit_nullifier(cert, out_index, P)
        res = store.claim(H("deliver", nul), nul, lambda s: b"")
        if res[0] != "new":
            raise Refused("payee's check: already delivered against this credit")
        return "deliver"

    def advance(self, cert: Certificate):
        if getattr(self.P, "chain_seed", False):
            from . import chainseed
            chainseed.record(self.P, self.roster, cert)
            chainseed.trim(self.P, self.roster, cert)
        self.head, self.last = cert.body["new_head"], cert
        if self.hkey is not None and isinstance(cert.owner, dict) and cert.owner.get("ots"):
            self.hkey.confirm(hashsig.leaf_of(bytes.fromhex(cert.owner["sig"])))
        if self.hidden:
            for body, nb, nf in self._hbuilt.values():
                if body is cert.body or body == cert.body:
                    self.bal_open, self.fc_open = nb, nf
                    break
            self._hbuilt = {}
        oi = getattr(self.roster, "optin", None)
        if oi is not None and getattr(self, "keep_openings", None) is not None and is_hidden(cert.body):
            from . import optin
            if optin.after_payment(self, oi[0], cert, oi[1], cert.body["new_head"].get("epoch")) is None:
                self.keep_openings.pop(tuple(o["c"] for o in cert.body["outputs"]), None)

class Lab:

    def __init__(self, P: Params, seats: int = 300, rotten: float = 0.0, memdir: str | None = None, seed=None,
                 stake: int = 22_000_000):
        import random
        self.P, self.roster, self.net, self.memdir = P, Roster(), Net(), memdir
        rnd = random.Random(seed)
        self.checkers = []
        for i in range(seats):
            c = Checker(f"s{i:05d}", P, self.roster, self.net, memdir)
            self.checkers.append(c)
            self.net.add(c)
        for c in rnd.sample(self.checkers, int(rotten * seats)):
            c.behavior = "rotten"
        for c in self.checkers:
            self.roster.stake[c.seat] = stake
        self.roster.tombstone_reepoch = P.fixes["tombstone"]
        self.roster.burn_by_tenure = P.fixes["burn_by_tenure"]
        self.roster.wire_horizon = P.unbond_epochs if P.fixes["wire_horizon"] else None
        if getattr(P, "wire_jury", 0):
            self.roster.wire_jury = {"m": P.wire_jury, "cap": P.wire_cap, "count": P.wire_stake_count,
                                     "whole": bool(getattr(P, "wire_stake_whole", False)),
                                     "distinct": bool(getattr(P, "distinct_nodes", False)),
                                     "tier": getattr(P, "wire_tier", ""),
                                     "canon": bool(getattr(P, "wire_canon", False))}
            if getattr(P, "wire_cap_stakes", False):
                self.roster.wire_jury["cap_stakes"] = True
                if getattr(P, "wire_cap_86", False):
                    self.roster.wire_jury["cap86"] = True
            if getattr(P, "wire_echo", False):
                self.roster.wire_jury["echo"] = P.delta if P.echo_w < 0 else P.echo_w
                if getattr(P, "wire_head_once", False) and getattr(P, "wire_canon", False):
                    self.roster.wire_jury["head_once"] = True
            if getattr(P, "wire_redraw", False):
                self.roster.wire_jury["redraw"] = P.wire_redraws
        self.roster.windows_in_time = P.fixes["windows_in_time"]
        if getattr(P, "lawful_optin", False):
            from . import optin
            self.optin_registry, self.optin_store = optin.Registry(), optin.RecordStore()
            self.roster.optin = (self.optin_registry, self.optin_store)
        if getattr(P, "seed_strike", False):
            from .strike import StrikeBook
            self.strike_book = StrikeBook(P, self.roster)

        self.roster.batch_signatures = P.batch_signatures
        self.roster.epoch_rand_on = getattr(P, "epoch_rand", False)
        self.roster.pop_keep = getattr(P, "pop_keep", False)
        if getattr(P, "counter_draw", False):
            self.roster.counter_draw = True
        if getattr(P, "balanced_ops", 0):
            for i, c in enumerate(self.checkers):
                self.roster.operator[c.seat] = f"op{i % P.balanced_ops:02d}"
        if getattr(P, "slash_hold", False):
            from . import slash
            self.roster.hold = slash.Hold(P, self.roster)
        if getattr(P, "pool_outflow", False):
            from . import outflow
            outflow.OutflowBook(P, self.roster).attach()
        self.roster.roster_delta = bool(getattr(P, "roster_delta", False))
        if P.batch_signatures:
            sigbatch.lib()
        self.roster.sign_key_sound = P.fixes["sign_key_sound"]
        tier_levels = None
        if getattr(P, "tier_pools", False):
            from . import pools
            tier_levels = pools.lab_tier_levels(self, fit=True)

        self.roster.new_epoch({c.seat: c.vk for c in self.checkers}, {c.seat: (c.bpk, c.bpop) for c in self.checkers},
                              P.fixes["proof_of_possession"], P.fixes["tombstone"],
                              P.fixes["bls_key_unique"], P.fixes["sign_key_unique"])
        if tier_levels is not None:
            from . import pools
            pools.TierPools(P, tier_levels, committee_size=pools.LAB_COMMITTEE,
                            default_tier=pools.LAB_DEFAULT_TIER).attach(self.roster)
        self.roster.key_rotation = P.key_rotation
        self.roster.bls_rotation = P.key_rotation

        if P.key_rotation:
            for c in self.checkers:
                c.ring[0] = c.sk
                c.held.add(c.vk)
                c.bring[0] = (c.bsk, c.bpk, c.bpop)
        self.wire_count = 0

        self.gf = None
        if P.stage1_floor is not None:
            from . import gf_stage1
            self.gf = gf_stage1.GFNet(self)

    def wire(self, payee: str, amount: int, rail="ACH", cur="USD") -> dict:

        self.wire_count += 1
        w = {"rail": rail, "ext_id": f"{rail}-{self.wire_count:08d}", "amount": amount, "payee": payee,
             "epoch": self.roster.current()}
        if cur != "USD":
            w["cur"] = cur
        jw = getattr(self.roster, "wire_jury", None)
        if jw and jw.get("canon"):
            from . import wirejury
            wl = self.__dict__.get("_wallets", {}).get(payee)
            if wl is not None and wl.head is not None:
                w["at"] = wirejury.head_ref(wl.head)
        if getattr(self.roster, "wire_jury", None):
            from . import wirejury
            q = {}
            if jw.get("echo") is not None:
                q = wirejury.sign_parallel(self.net.checkers, wirejury.jury(self.roster, w), w)
            for seat in ([] if jw.get("echo") is not None else wirejury.jury(self.roster, w)):
                try:
                    q[seat] = wirejury.sign_record(self.net.checkers[seat], w)
                except (Refused, Silent):
                    continue
        else:
            q = {c.seat: c.sk.sign(wire_msg(w)).signature.hex() for c in self.checkers if c.behavior != "silent"
                 and self.roster.key(w["epoch"], c.seat) is not None}
        self._wire_legs(w, q)
        ob = getattr(self.roster, "outflow", None)
        if ob is not None:
            ob.note_in(payee, amount, w["epoch"])
        out = {"kind": "wire", "wire": w, "quorum": q}
        if getattr(self.P, "stake_adapt", False):
            self.__dict__.setdefault("wire_log", []).append(out)
        if getattr(self.P, "committee_by_money", False):
            if getattr(self.roster, "tier_pools", None) is not None:
                self.sizer().take_wire(w)
        if jw and jw.get("redraw") and len(q) < 2 * jw["m"] // 3 + 1:
            out["stalled"] = True
        return out

    def redraw_wire(self, stalled: dict) -> dict:

        from . import wirejury
        jw = getattr(self.roster, "wire_jury", None) or {}
        if not jw.get("redraw"):
            raise Refused("wire_redraw is off")
        w0 = stalled["wire"]
        first = w0.get("redraw", w0["epoch"])
        e = self.roster.current()
        if not first < e <= first + jw["redraw"]:
            raise Refused(f"wire_redraw: epoch {e} is not after the first epoch {first} within {jw['redraw']}")
        w = dict(w0, epoch=e, redraw=first)
        js = wirejury.jury(self.roster, w)
        if jw.get("echo") is not None:
            q = wirejury.sign_parallel(self.net.checkers, js, w)
        else:
            q = {}
            for seat in js:
                try:
                    q[seat] = wirejury.sign_record(self.net.checkers[seat], w)
                except (Refused, Silent):
                    continue
        self._wire_legs(w, q)
        out = {"kind": "wire", "wire": w, "quorum": q}
        if getattr(self.P, "stake_adapt", False):
            self.__dict__.setdefault("wire_log", []).append(out)
        if len(q) < wirejury.need(jw["m"]):
            out["stalled"] = True
        return out

    def wires(self, payee: str, amount: int, rail="ACH", cur="USD") -> list:

        cap = getattr(self.P, "wire_cap", 0) or amount
        jw = getattr(self.roster, "wire_jury", None)
        if jw and jw.get("cap_stakes"):
            from . import wirejury
            if jw.get("cap86"):
                cap = max(1, wirejury.s86_floor(self.roster, self.roster.current(), jw["m"]) - 1)
            else:
                cap = wirejury.cap_of(self.roster, {"epoch": self.roster.current()}) or amount
        out = []
        once = bool(jw and jw.get("head_once"))
        while amount > 0:
            out.append(self.wire(payee, min(cap, amount), rail, cur))
            amount -= min(cap, amount)
            wl = self.__dict__.get("_wallets", {}).get(payee) if once else None
            if amount > 0 and wl is not None and "at" in out[-1]["wire"]:

                if not out[-1].get("stalled"):
                    try:
                        out[-1]["taken_in"] = wl.pay([], [out[-1]])
                    except (Refused, Silent, Stall) as x:
                        out[-1]["take_in_refused"] = str(x)
        return out

    def sign_wire(self, w: dict) -> dict:

        e = w["epoch"] if isinstance(w.get("epoch"), int) and 0 <= w["epoch"] < len(self.roster.epochs) else -1
        q = {c.seat: c.sk.sign(wire_msg(w)).signature.hex() for c in self.checkers if c.behavior != "silent"}
        self._wire_legs(w, q)
        return q

    def _wire_legs(self, w, seats):

        if self.gf is not None and self.P.fixes["wire_both_signatures"]:
            for s in seats:
                self.gf.sign_wire_leg(s, wire_msg(w))

    def opt_in(self, wallet, signed: dict) -> "str | None":

        if not getattr(self.P, "lawful_optin", False):
            return "lawful_optin is off"
        from . import optin
        why = self.optin_registry.accept(signed, wallet.head["index"])
        if why is None:
            optin.keep_on(wallet)
        return why

    def toll_total(self, e: int, bodies: list):

        from . import tollagg
        if not toll_agg(self.P):
            raise Refused("hidden_toll_agg is off")
        k = getattr(self.P, "toll_committees", 1)
        if k > 1:
            grand, outs = 0, []
            for i in range(k):
                part = [b for b in bodies if toll_share(self.P, b["new_head"]["account"]) == i]
                if not part:
                    continue
                v, o = self._toll_total_one(e, part, i)
                outs += o
                grand = None if (grand is None or v is None) else grand + v
            return grand, outs
        return self._toll_total_one(e, bodies, 0)

    def _toll_total_one(self, e: int, bodies: list, share: int):

        from . import tollagg
        seats = toll_committee(self.P, self.roster, e, share)
        n, t = toll_deal_shape(self.P, self.roster, e, share)
        by_seat = {c.seat: c for c in self.checkers}
        X = [self.roster.toll_keys[s] for s in seats]
        if getattr(self.P, "toll_open_lazy", False):
            return self._toll_total_lazy(bodies, seats, n, t, by_seat, X)
        good, shares, out = [], {j: [] for j in range(1, n + 1)}, []
        for body in bodies:
            nh = body["new_head"]
            C, d = hidden.pc(body["fee_c"]), body["toll_deal"]
            ctx = tollagg.ctx_of(nh["account"], nh["index"], body["fee_c"])
            mine, bad = {}, False
            for j, s in enumerate(seats, start=1):
                sh = tollagg.open_share(ctx, d, C, j, by_seat[s].tsk)
                if sh is None:
                    comp = tollagg.complain(ctx, d, j, by_seat[s].tsk)
                    bad = bad or tollagg.complaint_holds(ctx, d, C, X[j - 1], comp)
                mine[j] = sh
            if bad:
                out.append((nh["account"], nh["index"]))
                continue
            good.append((C, d))
            for j in mine:
                shares[j].append(mine[j])
        sums = {j: tollagg.member_sum(shares[j]) for j in shares}
        if getattr(self.P, "toll_sum_batch", False):
            sums = tollagg.sums_ok(good, sums)
        else:
            sums = {j: v for j, v in sums.items() if tollagg.sum_ok(good, j, *v)}
        return (tollagg.total(good, sums, t) if good else 0), out

    def _toll_total_lazy(self, bodies, seats, n, t, by_seat, X):

        from . import tollagg
        deals = []
        for body in bodies:
            nh = body["new_head"]
            deals.append((nh, hidden.pc(body["fee_c"]), body["toll_deal"],
                          tollagg.ctx_of(nh["account"], nh["index"], body["fee_c"])))
        took = {j: [tollagg.take_share(c, d, j, by_seat[s].tsk) for (_, _, d, c) in deals]
                for j, s in enumerate(seats, start=1)}
        live = list(range(len(deals)))

        def sums_of():
            return {j: tollagg.member_sum([took[j][i] for i in live]) for j in took}

        def check(sums):
            good = [(deals[i][1], deals[i][2]) for i in live]
            if getattr(self.P, "toll_sum_batch", False):
                return tollagg.sums_ok(good, sums)
            return {j: v for j, v in sums.items() if tollagg.sum_ok(good, j, *v)}

        sums = sums_of()
        ok = check(sums)
        bad = set()
        for j in sorted(set(sums) - set(ok)):
            s = seats[j - 1]
            for i in live:
                nh, C, d, c = deals[i]
                if i in bad or tollagg.open_share(c, d, C, j, by_seat[s].tsk) is not None:
                    continue
                comp = tollagg.complain(c, d, j, by_seat[s].tsk)
                if tollagg.complaint_holds(c, d, C, X[j - 1], comp):
                    bad.add(i)
        if bad:
            live = [i for i in live if i not in bad]
            ok = check(sums_of())
        out = [(deals[i][0]["account"], deals[i][0]["index"]) for i in sorted(bad)]
        good = [(deals[i][1], deals[i][2]) for i in live]
        return (tollagg.total(good, ok, t) if good else 0), out

    def toll_juries(self, bodies: list) -> dict:

        book = self.roster.__dict__.get("seed_slots", {})
        out = {}
        for b in bodies:
            oh, nh = b.get("old_head") or {}, b["new_head"]
            rec = book.get((oh.get("account"), oh.get("index")))
            cert = rec.get("cert") if isinstance(rec, dict) else rec
            if cert is None or body_digest(cert.body) != body_digest(b):
                raise Refused(f"toll_by_jury: no folded certificate of this body for {(nh['account'], nh['index'])}")
            out[(nh["account"], nh["index"])] = set(valid_signers(self.P, self.roster, cert)) | \
                set(valid_approvers(self.P, self.roster, cert))
        return out

    def toll_net_epoch(self, e: int, bodies: list, juries: "dict | None" = None) -> dict:

        if not getattr(self.P, "toll_net", False):
            raise Refused("toll_net is off")
        from . import misstally
        done = self.roster.__dict__.setdefault("toll_netted", {})
        if e in done:
            raise Refused(f"toll_net: epoch {e} already netted")
        if not 0 <= e < len(self.roster.epochs):
            raise Refused(f"toll_net: no epoch {e}")
        seen = set()
        for body in bodies:
            nh = body["new_head"]
            k = (nh["account"], nh["index"])
            if k in seen:
                raise Refused(f"toll_net: body {k} given twice")
            seen.add(k)
        if not toll_agg(self.P) and not all(_int(b.get("fee")) and b["fee"] >= 0 for b in bodies):
            raise Refused("toll_net: a body carries no clear toll (hidden toll needs hidden_toll_agg)")
        if getattr(self.P, "toll_by_jury", False):
            from . import stallredraw
            if toll_agg(self.P):
                raise Refused("toll_by_jury: clear tolls only (OPEN with hidden_toll_agg)")

            if juries is None:
                juries = self.toll_juries(bodies)
            res = stallredraw.toll_split(self.P, self.roster, e, bodies, juries)
            done[e] = res
            return res
        tp = getattr(self.roster, "tier_pools", None) if getattr(self.P, "tier_pools", False) else None
        if tp is None:
            groups = {None: (bodies, None)}
        else:
            names = [lv.name for lv in tp.levels]
            if getattr(self.P, "tier_nested", False):
                serves = {t: set(names[i:]) for i, t in enumerate(names)}
            else:
                serves = {t: {t} for t in names}
            groups = {lv.name: ([b for b in bodies if tp.tier_of_account(b["new_head"]["account"]) == lv.name],
                                [s for s in self.roster.epochs[e] if tp.tier_of_seat(self.roster, e, s) in serves[lv.name]])
                      for lv in tp.levels}
        res = {"total": 0, "fund": 0, "shares": {}, "left_out": [], "by_tier": {}}
        for t, (bs, seats) in groups.items():
            if toll_agg(self.P):
                total, out = self.toll_total(e, bs) if bs else (0, [])
            else:
                total, out = sum(b["fee"] for b in bs), []
            fund = int(total * self.P.toll_fund_share)
            shares = misstally.toll_shares(self.P, self.roster, e, total - fund, seats)
            fund += total - fund - sum(shares.values())
            res["total"] += total
            res["fund"] += fund
            res["left_out"] += out
            for u, q in shares.items():
                res["shares"][u] = res["shares"].get(u, 0) + q
            if t is not None:
                res["by_tier"][t] = {"total": total, "fund": fund, "shares": shares}
        if tp is None:
            del res["by_tier"]
        done[e] = res
        return res

    @property
    def fund(self):

        return roster_fund(self.P, self.roster)

    def fund_credit(self, e: int) -> dict:

        done = self.roster.__dict__.get("toll_netted", {})
        if e not in done:
            raise Refused(f"withdrawal_fund: epoch {e} not netted yet (toll_net_epoch)")
        try:
            return self.fund.credit(e, done[e]["fund"])
        except ValueError as x:
            raise Refused(str(x))

    def money_out(self, cert, out_index: int) -> "str | None":

        from . import outflow
        P, r = self.P, self.roster
        if not getattr(P, "pool_outflow", False) or outflow.book(r) is None:
            return "pool_outflow is off"
        try:
            c = cert_copy(P, cert)
        except Refused as x:
            return x.why
        why = cert_valid(P, r, c) or acceptance_ok(P, r, c, check_wires=False)
        if why:
            return "not a certified, accepted transition: " + why
        if getattr(P, "evidence_lock", False):
            ne = c.body["new_head"].get("epoch")
            if not _int(ne) or not r.current() > ne + evidence_epochs(P):
                return "evidence lock: money out waits until the payment's evidence period has ended"
        return outflow.out_of(P, r, c, out_index)

    def withdraw(self, ref: str, owed: int, held: int) -> dict:

        try:
            return self.fund.draw(ref, owed, held)
        except ValueError as x:
            raise Refused(str(x))

    def make_whole(self, wallet: "Wallet", fold: dict) -> dict:

        P, r = self.P, self.roster
        if not (getattr(P, "fund_payouts", False) and getattr(P, "withdrawal_fund", False)):
            raise Refused("fund_payouts (with withdrawal_fund) is off")
        cert, out = fold.get("cert_obj"), fold.get("out")
        if not isinstance(cert, Certificate) or type(out) is not int or not 0 <= out < len(cert.body["outputs"]):
            raise Refused("make_whole: a credit names its certificate and output")
        h, d = cert.spent_head(), cert.digest().hex()
        first = r.__dict__.get("seed_slots", {}).get((h.get("account"), h.get("index")))
        if first is None or first.digest().hex() == d:
            raise Refused("make_whole: this credit's slot holds no other body (not refused as a double spend)")
        if (h.get("account"), h.get("index")) not in r.__dict__.get("seed_conflicts", {}):
            raise Refused("make_whole: no double spend recorded for this slot")
        fe = r.__dict__.get("seed_refused", {}).get(d)
        if fe is None:
            raise Refused("make_whole: this credit was never refused at a fold")
        start = cert.body["new_head"]["epoch"]
        if fe - start >= P.fund_whole_epochs:
            raise Refused(f"make_whole: first tried to fold in epoch {fe}, past the {P.fund_whole_epochs} epochs from "
                          f"epoch {start}")
        why = sigs_ok(P, r, cert)
        if why:
            raise Refused("make_whole: the refused credit is not certified: " + why)
        o = cert.body["outputs"][out]
        if not addressed_to(P, o, wallet.account, fold):
            raise Refused("make_whole: credit not addressed to this account")
        val = credit_value(P, fold, o)
        if not _int(val) or val <= 0:
            raise Refused("make_whole: a hidden credit is opened to the fund (the fund pays a figure)")
        try:
            res = self.fund.pay("whole", f"{d}:{out}", val)
        except ValueError as x:
            raise Refused(str(x))
        res["wire"] = self.wire(wallet.account, res["paid"], rail="FUND") if res["paid"] > 0 else None
        return res

    def open_account(self, name: str, funds: int, cur: str = "USD", tier: "str | None" = None,
                     kind: str = "coin", level: "int | None" = None) -> Wallet:

        rate = rate_at(self.P, self.roster, cur, self.roster.current()) or USD_RATE
        w = Wallet(self.P, self.roster, self.net, name, kind=kind)
        if level is not None:
            w.level_choice = level
        self.__dict__.setdefault("_wallets", {})[w.account] = w
        if tier is not None:
            tp = getattr(self.roster, "tier_pools", None)
            if tp is None:
                raise Refused("tier_pools: no tier pools attached to the roster")
            tp.open_in(w.account, tier)
        wire = self.wire(w.account, funds + units_up(self.P.open_fee, rate) + units_up(self.P.min_fee, rate), cur=cur)
        if w.head is None:
            w.head = genesis_head(w.account, self.roster.current(), self.roster.issue_beacon(self.P, w.account, wire),
                                  w.hidden)
        w.pay([], [wire], fee=fee_for(self.P, [], rate, w.hidden))
        return w

    def credit(self, cert: Certificate, out_index: int) -> dict:
        return {"kind": "credit", "cert_obj": cert, "out": out_index}

    def eject(self, seats):

        new, nb = {}, {}
        rot = self.roster.key_rotation
        nxt = self.roster.current() + 1
        if rot:
            last = self.roster.epochs[-1]
            for c in self.checkers:
                if c.seat not in seats and c.seat in last and c.seat not in self.roster.tombstoned:
                    c.rotate_key()
        for c in self.checkers:
            if c.seat in seats:
                fresh = Checker(c.seat, self.P, self.roster, self.net, self.memdir, behavior="honest")
                if self.gf is not None:
                    self.gf.install(fresh, fresh=True)
                if rot:
                    self.roster.hand_over(c.seat, fresh.vk, nxt, (fresh.bpk, fresh.bpop))
                    fresh.bring[nxt] = (fresh.bsk, fresh.bpk, fresh.bpop)
                    fresh.ring[nxt] = fresh.sk
                    fresh.held.add(fresh.vk)
                self.net.add(fresh)
                new[c.seat], nb[c.seat] = fresh.vk, (fresh.bpk, fresh.bpop)
            else:
                new[c.seat], nb[c.seat] = c.vk, (c.bpk, c.bpop)
        self.checkers = [self.net.checkers[s] for s in new]
        e = self.roster.new_epoch(new, nb, self.P.fixes["proof_of_possession"], self.P.fixes["tombstone"],
                                  self.P.fixes["bls_key_unique"], self.P.fixes["sign_key_unique"])
        if rot:
            for c in self.checkers:
                if e in c.ring:
                    c.sk = c.ring[e]
                if e in c.bring:
                    c.bsk, c.bpk, c.bpop = c.bring[e]
                c.retire_keys()
        return e

    def tick(self, epochs: int = 1):

        for _ in range(epochs):
            if self.roster.key_rotation:
                last = self.roster.epochs[-1]
                for c in self.checkers:
                    if c.seat in last and c.seat not in self.roster.tombstoned:
                        c.rotate_key()
            self.roster.new_epoch(dict(self.roster.epochs[-1]), {c.seat: (c.bpk, c.bpop) for c in self.checkers},
                                  self.P.fixes["proof_of_possession"], self.P.fixes["tombstone"],
                                     self.P.fixes["bls_key_unique"], self.P.fixes["sign_key_unique"])
            if self.roster.key_rotation:
                now = self.roster.current()
                for c in self.checkers:
                    if now in c.ring:
                        c.sk = c.ring[now]
                    if now in c.bring:
                        c.bsk, c.bpk, c.bpop = c.bring[now]
                    c.retire_keys()

    def clock_tick(self, now: float | None = None) -> int:

        L = getattr(self.P, "epoch_seconds", 0)
        if not L:
            return 0
        import time as _t
        now = _t.monotonic() if now is None else now
        t0 = getattr(self, "_epoch_clock", None)
        if t0 is None:
            self._epoch_clock = now
            return 0
        k = int((now - t0) // L)
        if k > 0:
            self.tick(k)
            self._epoch_clock = t0 + k * L
        return max(k, 0)

    def rekey_bls(self, seat: str, pk: bytes, pop: bytes) -> int:

        nb = {c.seat: (c.bpk, c.bpop) for c in self.checkers}
        nb[seat] = (pk, pop)
        return self.roster.new_epoch(dict(self.roster.epochs[-1]), nb, self.P.fixes["proof_of_possession"], self.P.fixes["tombstone"],
                                     self.P.fixes["bls_key_unique"], self.P.fixes["sign_key_unique"])

    def places(self, wallet: Wallet):
        return signer_places(self.P, self.roster, wallet.head)

    def burn_seed_conflicts(self) -> list:

        out = []
        for key, c in sorted(self.roster.__dict__.get("seed_conflicts", {}).items()):
            if not c["burned"] and c["named"]:
                out.append((key, burn(self.roster, c["named"], 0, c["epoch"])))
                c["burned"] = True
        return out

    def fold_misses(self, items) -> int:

        if not getattr(self.P, "miss_reports", False):
            raise Refused("miss_reports is off")
        from . import miss
        book = self.roster.__dict__.setdefault("miss_book", miss.MissBook())
        return book.fold(self.P, self.roster, items)

    def stake_adapt_epoch(self, e: int | None = None, reports: "list | None" = None) -> dict:

        from . import stakeadapt
        tp = getattr(self.roster, "tier_pools", None)
        if not (getattr(self.P, "stake_adapt", False) and getattr(self.P, "tier_pools", False) and tp is not None):
            return {}
        ad = tp.adapter or stakeadapt.Adapter(self.P, tp).attach()
        e = self.roster.current() if e is None else e
        if reports is None:
            lay = tp.layout(self.roster, e)["seat"]
            reports = []
            for c in self.checkers:
                t = lay.get(c.seat, (None,))[0]
                if t is None or t == ad.wire_tier or c.behavior == "silent":
                    continue
                u = 0.0 if c.behavior == "rotten" else stakeadapt.report_use(self.P, c)
                reports.append({"node": c.seat, "epoch": e, "use": u})
        for r in reports:
            try:
                ad.take_report(r)
            except Refused:
                continue
        recs = [r for r in self.__dict__.get("wire_log", []) if r["wire"].get("epoch") == e]
        return ad.adapt(self.roster, e, recs)

    def committee_size_epoch(self, e: int | None = None) -> dict:

        tp = getattr(self.roster, "tier_pools", None)
        if not (getattr(self.P, "committee_by_money", False) and getattr(self.P, "tier_pools", False) and tp is not None):
            return {}
        return self.sizer().set_next(self.roster, self.roster.current() if e is None else e)

    def sizer(self):

        from . import committeesize
        tp = getattr(self.roster, "tier_pools", None)
        return tp.sizer or committeesize.Sizer(self.P, tp).attach()

    def stall_leak_epoch(self, e: int | None = None) -> dict:

        if not getattr(self.P, "stall_leak", False):
            raise Refused("stall_leak is off")
        from . import leak
        return leak.apply(self.P, self.roster, self.roster.current() if e is None else e)

    def tally_send(self, head: dict, stmts=None) -> int:

        if not getattr(self.P, "miss_tally", False):
            raise Refused("miss_tally is off")
        from . import misstally
        book = self.roster.__dict__.setdefault("tally_book", misstally.TallyBook(self.P, self.roster))
        return book.send(self.P, self.roster, head, misstally.statements(self, head) if stmts is None else stmts)

    def tally_send_batch(self, heads: list, lists=None) -> int:

        if not getattr(self.P, "miss_tally", False):
            raise Refused("miss_tally is off")
        from . import misstally
        book = self.roster.__dict__.setdefault("tally_book", misstally.TallyBook(self.P, self.roster))
        if lists is None:
            lists = misstally.juror_lists([st for h in heads for st in misstally.statements(self, h)])
        if not getattr(self.P, "tally_merge", False):
            by = {misstally.slot(h): h for h in heads}
            per: dict = {}
            for st in (x for v in lists.values() for x in v):
                per.setdefault(st[0], []).append(st)
            return sum(book.send(self.P, self.roster, by[s], sorted(v, key=lambda x: (x[0], x[1], x[2])))
                       for s, v in sorted(per.items(), key=lambda kv: repr(kv[0])) if s in by)
        return book.send_merged(self.P, self.roster, heads, lists)

    def tally_close(self, e: int | None = None) -> dict:

        if not getattr(self.P, "miss_tally", False):
            raise Refused("miss_tally is off")
        from . import misstally
        book = self.roster.__dict__.setdefault("tally_book", misstally.TallyBook(self.P, self.roster))
        return book.close(self.P, self.roster, self.roster.current() if e is None else e)

    def tally_answer(self, e: int | None = None) -> list:

        if not getattr(self.P, "tally_answer", False) or not getattr(self.P, "miss_tally", False):
            raise Refused("tally_answer or miss_tally is off")
        from . import misstally
        book = self.roster.__dict__.setdefault("tally_book", misstally.TallyBook(self.P, self.roster))
        return misstally.answer_all(self, book, self.roster.current() if e is None else e)

    def tally_epoch(self, e: int | None = None) -> list:

        if not getattr(self.P, "miss_tally", False):
            raise Refused("miss_tally is off")
        from . import misstally
        R = self.roster
        e = R.current() if e is None else e
        if getattr(self.P, "tally_answer", False):
            self.tally_answer(e)
        if getattr(self.P, "silence_policy", ""):
            gone, keys = misstally.policy(self.P, R, e)
            R.new_epoch(keys, {c.seat: (c.bpk, c.bpop) for c in self.checkers if c.seat in keys},
                        self.P.fixes["proof_of_possession"], self.P.fixes["tombstone"],
                        self.P.fixes["bls_key_unique"], self.P.fixes["sign_key_unique"])
            return sorted(gone)
        gone = set(misstally.removals(self.P, R, e))
        keys = {s: k for s, k in R.epochs[-1].items() if s not in gone}
        R.new_epoch(keys, {c.seat: (c.bpk, c.bpop) for c in self.checkers if c.seat in keys},
                    self.P.fixes["proof_of_possession"], self.P.fixes["tombstone"],
                    self.P.fixes["bls_key_unique"], self.P.fixes["sign_key_unique"])
        return sorted(gone)

    def miss_epoch(self, e: int | None = None) -> list:

        from . import miss
        R = self.roster
        e = R.current() if e is None else e
        book = R.__dict__.setdefault("miss_book", miss.MissBook())
        gone = set(book.removals(self.P, R, e))
        keys = {s: k for s, k in R.epochs[-1].items() if s not in gone}
        R.new_epoch(keys, {c.seat: (c.bpk, c.bpop) for c in self.checkers if c.seat in keys},
                    self.P.fixes["proof_of_possession"], self.P.fixes["tombstone"],
                    self.P.fixes["bls_key_unique"], self.P.fixes["sign_key_unique"])
        return sorted(gone)

    def run_audits(self, coin=None) -> list:

        import random
        coin = coin or random.SystemRandom().random
        P, R, found = self.P, self.roster, []
        for d, cert in list(R.audit_queue.items()):
            e = audit_epoch(cert)
            if e is None or e > R.current():
                continue
            R.audit_queue.pop(d, None)
            hit = None
            a = auditor_for(P, R, cert) if P.audit_rate else None
            if a is not None:
                named = seat_audit(self.net.checkers.get(a), cert)
                if named:
                    hit = {"by": "audit", "seat": a, "named": named}
            if hit is None and P.hunt_rate:
                try:
                    near = set(signer_places(P, R, cert.spent_head())) | set(verifier_places(P, R, cert.spent_head()))
                except Refused:
                    near = set()
                for s in sorted(near):
                    if s in (cert.sigs or {}) or s in (cert.accept or {}):
                        if coin() < P.hunt_rate:
                            named = seat_audit(self.net.checkers.get(s), cert)
                            if named:
                                hit = {"by": "hunt", "seat": s, "named": named}
                                break
            if hit is not None:
                hit.update(cert=d.hex(), epoch=e)
                if getattr(P, "forgery_no_burn", False):
                    hit["burn"] = {"seats_burned": 0, "burned": 0, "to_fund": 0, "refused_copy_value": 0,
                                   "opened": None, "kept": list(hit["named"])}
                else:
                    hit["burn"] = burn(R, hit["named"], 0, key_epoch(P, R, cert.body))
                hit["payer"] = convict_payer(P, R, cert)
                report_caught(P, R, self.net, cert, hit["seat"])
                R.audit_found.append(hit)
                found.append(hit)
        return found

    def report_caught(self, cert, finder: str) -> "dict | None":

        return report_caught(self.P, self.roster, self.net, cert, finder)

    def set_behavior(self, seats, behavior):
        for s in seats:
            self.net.checkers[s].behavior = behavior
