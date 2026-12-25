(* RRBA7_376.v — 11 machine-checked BB(7) RRBA proofs (shard 376) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_376_00 : ~halts (TM_from_str "1RB1RC_0RC0RE_1LD1RA_0LC1LF_1LC0RE_1LG1LB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_376_01 : ~halts (TM_from_str "1RB1RA_0LC0RD_1LA1LC_0LB1RE_1RF0RG_0RB---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_376_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LE0LD_1LE---_1RB0LF_0LG0RA_1LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_376_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LE_1RA0LF_0LE1LG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_376_04 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RB_1LE0RB_1LF1LG_0LD1LA_1RD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_376_05 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RC_0RE1LB_0LA1LF_0LG0LC_0RE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_376_06 : ~halts (TM_from_str "1RB---_1LC1LG_0LA0LD_0LE0RE_0RF0LB_1LE0RG_1RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_376_07 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RD1LD_1LE1RG_1RF0LB_0LA0RA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_376_08 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_0LE---_0LG0LF_1LD1LA_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_376_09 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RA0LD_1LE1LG_1LF---_1LA0RA_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_376_10 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LB_1RE1RD_1LA1RD_0RB1LG_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
