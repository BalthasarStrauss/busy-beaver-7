(* RRBA7_3238.v — 1 machine-checked BB(7) RRBA proofs (shard 3238) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3238_00 : ~halts (TM_from_str "1RB1LB_1RC1LG_0LD1RF_1LD0LE_1LA1LF_1LE0RC_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
