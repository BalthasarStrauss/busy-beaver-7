(* RRBA7_319.v — 10 machine-checked BB(7) RRBA proofs (shard 319) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_319_00 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_0RE1RF_1RE0RB_0LE---_1RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_319_01 : ~halts (TM_from_str "1RB1RA_0LC0RA_0RD1LD_1LE0LD_0LF0LB_0RG1LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_319_02 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD1RC_0RB1LE_1LF0LD_0LG1RC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_319_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1LA_1RE1RF_1RF---_0RG1LC_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_319_04 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1RA_0LG1LE_0RC0RF_---1LD_0LB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_319_05 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1RC_0RB1LE_0LF0LA_1LC0LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_319_06 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_1RE0RE_0LF0RA_1LC0RD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_319_07 : ~halts (TM_from_str "1RB---_0RC1LG_1RD1RE_0RE1RF_1LF0LB_1RC0LB_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_319_08 : ~halts (TM_from_str "1RB1LA_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LG0LE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_319_09 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LD0RB_0LE---_1LF0RG_1LA0LA_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
