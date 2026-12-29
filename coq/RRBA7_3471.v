(* RRBA7_3471.v — 30 machine-checked BB(7) RRBA proofs (shard 3471) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3471_00 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LE1LD_0LC1LB_1RA1LA_0RG0RD_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_01 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RG_1LA1LD_0RF1LE_1RF1RA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_02 : ~halts (TM_from_str "1RB0RE_0LC1RG_---1LD_1LE0RA_1LF0LD_1RD0LE_0RB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_03 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1LD_1RE1RG_1LA1LF_1RD0LC_1RF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_04 : ~halts (TM_from_str "1RB1RE_1LC0LE_0RE1LD_1LB0RF_0RA1RF_0LG0RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_05 : ~halts (TM_from_str "1RB1RF_0LB0LC_1RA0LD_1LE1LG_1LC---_1RC0RF_1LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_06 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LF1RA_0RG0RB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_07 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_1LC1LA_1LB1LA_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_08 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RA_0RC0LE_0LA1RF_0RD0RB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_09 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RD_0RF0LE_1LD1LF_0RB0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_10 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1LD_0LE0LD_1RE0RF_1LD1RG_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_11 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD0LF_0LE0RA_0LG0LF_1LD1LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_12 : ~halts (TM_from_str "1RB---_0LC0RG_1LE1LD_1LC0RF_1RC1LA_0LG1RD_1LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_13 : ~halts (TM_from_str "1RB---_1LC0RD_0RE0LD_1LE0LB_1RF1RG_1LG1RC_0RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_14 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RE0LD_1LB1RF_1LG0RA_1RC---_0LF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_15 : ~halts (TM_from_str "1RB0LC_0LC0RC_1RE1LD_1LB---_0RF0LA_0RA1LG_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_16 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LE1LD_0LB0LC_1RF1RG_---0RB_1RC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_17 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1RF0LD_1LE0RB_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_18 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RG_---0LE_1LB1LF_1LE0LC_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_19 : ~halts (TM_from_str "1RB0LF_1LC1LB_---0RD_1RA1RE_1LA1RD_1LG0LD_1RE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_20 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD1RA_1LE---_0RG0LA_0RG1LE_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_21 : ~halts (TM_from_str "1RB0RA_0LC0LE_0LD1LC_1RD0RA_1LG1LF_1LG---_0RD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_22 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_0RG0LG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_23 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RA_0LE0LF_1RA1LD_0RB0LG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_24 : ~halts (TM_from_str "1RB1LC_1RC1RA_0RD1RE_0LE1RG_1LF0LF_---1LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_25 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LD0LC_1LE0RF_1RD0LB_0RB---_0RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_26 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD0RA_1LE1RG_0RB1LF_1RA0LE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_27 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RE0LD_1LC1LE_0RA0LF_1RA1RB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_28 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB0RA_0LF1LE_1LC1LB_1RA---_0LE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3471_29 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB0RE_1LE1LB_1RA0RF_1RA1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
