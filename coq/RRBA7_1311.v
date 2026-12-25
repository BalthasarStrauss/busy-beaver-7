(* RRBA7_1311.v — 1 machine-checked BB(7) RRBA proofs (shard 1311) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1311_00 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1RE0LA_0RA0RF_0RG1LD_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
