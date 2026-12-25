(* RRBA7_1873.v — 1 machine-checked BB(7) RRBA proofs (shard 1873) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1873_00 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LA1RA_0LC1RE_0LE1LF_0LG0LD_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
