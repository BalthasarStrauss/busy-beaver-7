(* RRBA7_3169.v — 1 machine-checked BB(7) RRBA proofs (shard 3169) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3169_00 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD1RF_1LD0LA_0LB1LG_1RD---_1RB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
