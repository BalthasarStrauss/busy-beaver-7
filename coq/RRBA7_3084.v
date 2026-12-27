(* RRBA7_3084.v — 1 machine-checked BB(7) RRBA proofs (shard 3084) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3084_00 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LE_1LC0RA_1LF1LC_1RG0RG_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
