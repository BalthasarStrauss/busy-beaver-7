(* RRBA7_1319.v — 1 machine-checked BB(7) RRBA proofs (shard 1319) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1319_00 : ~halts (TM_from_str "1RB0LF_1LC0LF_0RD0LD_1RE0LG_1LE0RA_1LB0RC_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
