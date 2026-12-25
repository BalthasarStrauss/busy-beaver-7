(* RRBA7_1432.v — 1 machine-checked BB(7) RRBA proofs (shard 1432) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1432_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LD0LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
