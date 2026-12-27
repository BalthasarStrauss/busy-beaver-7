(* RRBA7_3399.v — 1 machine-checked BB(7) RRBA proofs (shard 3399) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3399_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE0LD_0RB0LF_1LF1RG_1LA---_1RB1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
