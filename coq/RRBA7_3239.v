(* RRBA7_3239.v — 1 machine-checked BB(7) RRBA proofs (shard 3239) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3239_00 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LD1RC_---0LE_1LA1LF_1LE0RB_1RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
