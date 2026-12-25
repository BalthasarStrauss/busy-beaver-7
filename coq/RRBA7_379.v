(* RRBA7_379.v — 13 machine-checked BB(7) RRBA proofs (shard 379) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_379_00 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD0RC_0RB0LE_1LF---_1LA0LG_0LD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_379_01 : ~halts (TM_from_str "1RB1LF_1LC1LE_0RG1RD_0LA1RE_1LF0RC_0LB1LB_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_379_02 : ~halts (TM_from_str "1RB1LB_1LC1LE_0LD0LB_1RE0RE_0RF0LF_1LG1RF_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_379_03 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RC_0LA1LF_1RE0RB_1RG0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_379_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0LE1RG_0RE1RF_1LG1RB_0LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_379_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE1LF_1RE1LD_1LG0LC_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_379_06 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RC_1RA0LE_---0LF_1LB0LG_0RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_379_07 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RE_1LE1RB_0RF0LB_0LD1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_379_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1LB_1RC0LF_0LC1RB_1RA1LA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_379_09 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_1LF0LG_0LA---_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_379_10 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RF1LA_0RA1LE_1LG1LC_1RD0RD_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_379_11 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RC_0RA1LC_0LG1LE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_379_12 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD1LE_1RA0LE_0RA1LD_1LB1RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
