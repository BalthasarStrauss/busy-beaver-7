(* RRBA7_1220.v — 1 machine-checked BB(7) RRBA proofs (shard 1220) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1220_00 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD0RD_1LE0LG_0RB1LF_1RA0LE_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
