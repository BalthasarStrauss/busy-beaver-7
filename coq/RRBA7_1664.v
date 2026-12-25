(* RRBA7_1664.v — 1 machine-checked BB(7) RRBA proofs (shard 1664) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1664_00 : ~halts (TM_from_str "1RB1RE_1LC1LG_0RE0LD_0LB---_1RF1LF_0RA0RC_1LC1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
