(* RRBA7_3215.v — 1 machine-checked BB(7) RRBA proofs (shard 3215) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3215_00 : ~halts (TM_from_str "1RB1RF_1LC1RC_1LE1RD_1RG0RB_0RD1LF_1RA0LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
