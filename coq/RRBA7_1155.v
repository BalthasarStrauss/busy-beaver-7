(* RRBA7_1155.v — 1 machine-checked BB(7) RRBA proofs (shard 1155) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1155_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LG0LD_1RE1LF_1RA0LB_0RE1RA_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
