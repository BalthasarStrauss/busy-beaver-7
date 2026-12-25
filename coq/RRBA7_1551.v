(* RRBA7_1551.v — 1 machine-checked BB(7) RRBA proofs (shard 1551) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1551_00 : ~halts (TM_from_str "1RB1RC_1LC---_1RA0LD_0LE1LE_1RF1LF_0RG1LC_0RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
