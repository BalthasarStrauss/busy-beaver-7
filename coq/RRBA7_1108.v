(* RRBA7_1108.v — 1 machine-checked BB(7) RRBA proofs (shard 1108) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1108_00 : ~halts (TM_from_str "1RB1RB_1LC1LG_1RE0LD_1LE---_1RF1LB_1LD1RG_0RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
