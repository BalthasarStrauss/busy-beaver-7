(* RRBA7_1445.v — 1 machine-checked BB(7) RRBA proofs (shard 1445) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1445_00 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD---_1LE0LG_0RF1LB_1LG1RF_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
