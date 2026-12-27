(* RRBA7_3300.v — 1 machine-checked BB(7) RRBA proofs (shard 3300) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3300_00 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA---_1LE0LA_0RA1LF_1RG0LE_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
