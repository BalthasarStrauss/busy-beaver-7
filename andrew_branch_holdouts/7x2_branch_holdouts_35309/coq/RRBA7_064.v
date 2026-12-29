(* RRBA7_064.v — 1 machine-checked BB(7) RRBA proofs (shard 64) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_064_00 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1RE0RB_1RA0RC_1RG1LC_1RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
