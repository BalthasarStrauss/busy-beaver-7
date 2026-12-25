(* RRBA7_117.v — 5 machine-checked BB(7) RRBA proofs (shard 117) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_117_00 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_0LB0LF_0LA0LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_117_01 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LB0LB_0LG1LD_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_117_02 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LB0LB_1LG1LD_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_117_03 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1RB0LB_0LG1LD_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_117_04 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RD_0LA1LC_0LG1LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
