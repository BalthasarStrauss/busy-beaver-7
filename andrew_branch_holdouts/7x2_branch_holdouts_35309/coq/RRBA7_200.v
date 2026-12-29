(* RRBA7_200.v — 1 machine-checked BB(7) RRBA proofs (shard 200) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_200_00 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RE_1LB0LD_1RA0RC_0RD1LD_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
