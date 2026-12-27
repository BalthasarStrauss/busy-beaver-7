(* RRBA7_3117.v — 1 machine-checked BB(7) RRBA proofs (shard 3117) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3117_00 : ~halts (TM_from_str "1RB1RC_0RC0LE_1RD0RG_1LB---_1LF1RA_0LE1LA_0RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
