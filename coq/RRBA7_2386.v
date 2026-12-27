(* RRBA7_2386.v — 30 machine-checked BB(7) RRBA proofs (shard 2386) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2386_00 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0LB_1RF0LE_0RD1RB_0RG0RF_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_01 : ~halts (TM_from_str "1RB---_1RC0RB_1LC0LD_1RC1LE_1LA1LF_1RB0LG_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_02 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LE_1RE1RF_1LC0LB_0RG0RC_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LG0RB_1LE1RA_0LF---_0LC0LD_1RG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_04 : ~halts (TM_from_str "1RB0LC_0LC1RF_0RF0RD_0RE---_1RC1RA_1LG0RB_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_05 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0RG_0LB0RB_1LA0LF_1RF0RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_06 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB1LD_1LA0LG_0LD1RF_---1RG_0RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_07 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LC0LA_0RA1RE_1LF1LA_1LG0LE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RE1LD_1RA0LC_0RA1LG_1LF1LE_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_09 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD1LD_0RD0RE_1RB0LF_1LE1LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_10 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RE1RD_0RE---_1LA0RG_0RB0RC_0LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_11 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD0RD_0LA0RG_0LF0RB_0RC1LE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_12 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1LD_0RD0RA_1LA1LG_1RB1RA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_13 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RA_1LA---_1RE1LF_0RG0LA_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0LG_1RB0LE_0RA1LA_1LG1RE_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_15 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LE0RD_1LE0RB_0LF1RB_1LA0LD_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_16 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LE1LA_0RC0RB_1RD0LF_0LG1LC_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_17 : ~halts (TM_from_str "1RB0RD_1LC0LA_---0LD_1LE1RF_1RF0LG_0RG0RA_1LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_18 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD1LA_0RA1LG_0LF1RA_1LF0LC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_19 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RE1RD_1RC0LE_0RA1LB_---1RG_0RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_20 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RE_0LC1LC_0RF0LC_0RG---_0LG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_21 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RF1LA_1RA1RE_0LF0RC_---1LG_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_22 : ~halts (TM_from_str "1RB1LB_1LC1LE_---0LD_1RA1LG_1LA1RF_0LB1RD_0LE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_23 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD0RG_0LA1LE_0LF1LE_0LC---_0RG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_24 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0RB_1RA0LC_1RF---_1RG0LD_1LF0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_25 : ~halts (TM_from_str "1RB1LC_1LB1RA_0LF0LD_0LE1LC_1RF1LG_0RA0RE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_26 : ~halts (TM_from_str "1RB1LC_1LC1RA_0LF0LD_0LE1LC_1RF1LG_0RA0RE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_27 : ~halts (TM_from_str "1RB1LC_1RC1RB_0LD1LD_1RE0RD_0LE0LF_1LA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_28 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_0LE---_0LG0LF_0LD1LA_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2386_29 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RD1LD_0RD0RE_1RA0LF_1LE1LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
