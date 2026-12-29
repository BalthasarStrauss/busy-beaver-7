(* RRBA7_227.v — 1 machine-checked BB(7) RRBA proofs (shard 227) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_227_00 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LD1LD_1RE0LC_0RE1RA_1RA0RG_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
