(* RRBA7_4265.v — 1 machine-checked BB(7) RRBA proofs (shard 4265) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4265_00 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD0LB_0RE0LB_1RA1RE_1RB0RG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
