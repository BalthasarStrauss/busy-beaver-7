(* RRBA7_3609.v — 1 machine-checked BB(7) RRBA proofs (shard 3609) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3609_00 : ~halts (TM_from_str "1RB1LD_0LC---_1LG0LD_1LE0LF_1RA0LB_1LC0RG_1RF0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
