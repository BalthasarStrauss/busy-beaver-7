(* RRBA7_124.v — 5 machine-checked BB(7) RRBA proofs (shard 124) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_124_00 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RF1LD_0LE0LG_1LA0LC_1RA1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_124_01 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF1LD_0LE1LG_1LA1LG_1LB1RC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_124_02 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB1LD_0LE---_1LF1RE_1LG0LF_0LB1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_124_03 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RE0LD_0LC0RF_0RD0RG_1LA0RA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_124_04 : ~halts (TM_from_str "1RB0RC_1LC0RC_0RA0LD_0LE---_1LF0LD_1RB0LG_1LD1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
