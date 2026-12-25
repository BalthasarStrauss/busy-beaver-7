(* RRBA7_2192.v — 1 machine-checked BB(7) RRBA proofs (shard 2192) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2192_00 : ~halts (TM_from_str "1RB1LF_0LC0RA_1LE0RD_1RC1RF_0RB0LB_0LA0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
