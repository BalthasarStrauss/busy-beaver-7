(* RRBA7_618.v — 22 machine-checked BB(7) RRBA proofs (shard 618) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_618_00 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD---_1LE1RD_0LB1LG_0RC1LC_0RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RE0RA_0RA1LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_02 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD0LE_1RE1LF_1LD1RG_---0LB_0RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA0LD_1LC1LF_1LF---_1LD0RG_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_04 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD1LE_0LE---_1LF1LA_1LA0RG_1LC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_05 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LE1RD_1LB0RD_0LB0LA_1RE0RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_06 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RF0LD_1LE0LE_0RA1RB_---1RG_1LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_07 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE1LG_1LF1RD_1RB0LA_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_08 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_1LA1LG_1LF0RA_0LC1RA_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_09 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_0LE1LE_0RE0RF_1RG1LB_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_10 : ~halts (TM_from_str "1RB0LE_0RC1LC_0RD0LF_1LD1RE_1RC1LA_0RB0LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_11 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1RD_1RA1RC_0RA1LF_---0LB_0LE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_12 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD1LA_0LC1LE_1RE1RF_1LC0RF_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_13 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_0RE0LE_0RB1LB_0LA0RF_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_14 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0LB_0RE---_1LA1RA_1RE1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_15 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1LD1RF_---0RB_1LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_16 : ~halts (TM_from_str "1RB1LC_1RC1LC_1RD0LD_1LE0RF_0LB1LA_0RG1LD_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_17 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0LB_1LA1RD_1LC1LF_1LG0LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_18 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LG_1RE---_1LB0RF_0LB1RE_0LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_19 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RD_0RE---_1LA1RA_0LG1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_20 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LE1LB_1RA0RF_1RA1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_618_21 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RC_1LE0LE_0RF1LA_0RG1RB_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
