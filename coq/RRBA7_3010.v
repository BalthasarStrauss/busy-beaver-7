(* RRBA7_3010.v — 1 machine-checked BB(7) RRBA proofs (shard 3010) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3010_00 : ~halts (TM_from_str "1RB1RF_0RC1RD_1RD---_1LE0RA_0LG1LF_1RA0LE_1RB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
