(* RRBA7_999.v — 1 machine-checked BB(7) RRBA proofs (shard 999) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_999_00 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LG1LD_1LE1LF_1LA0RC_1LD0RB_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
