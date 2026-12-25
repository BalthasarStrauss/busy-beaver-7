(* RRBA7_1845.v — 1 machine-checked BB(7) RRBA proofs (shard 1845) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1845_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LD1RD_1RE0LE_0LB1RC_0RA0RG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
