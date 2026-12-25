(* RRBA7_1532.v — 1 machine-checked BB(7) RRBA proofs (shard 1532) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1532_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE0LD_0LC1RB_1RA0RA_0RB0RD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
