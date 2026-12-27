(* RRBA7_3288.v — 1 machine-checked BB(7) RRBA proofs (shard 3288) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3288_00 : ~halts (TM_from_str "1RB0LB_1RC1RF_1RD1RD_1LE1RG_0RD1LF_1RA0LE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
