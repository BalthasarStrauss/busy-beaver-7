(* RRBA7_3310.v — 1 machine-checked BB(7) RRBA proofs (shard 3310) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3310_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF1LD_0LE1LG_1LC---_0RB0LB_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
