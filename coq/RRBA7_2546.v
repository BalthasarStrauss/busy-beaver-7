(* RRBA7_2546.v — 30 machine-checked BB(7) RRBA proofs (shard 2546) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2546_00 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD1LF_1LB0RA_1LC1LG_1RF0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_01 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RG_1LE1RE_1RA0LF_1RG1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_02 : ~halts (TM_from_str "1RB1RD_0RC1RG_0LC1LD_1RA0LE_0RF1RC_1RF0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_03 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD0LF_1LE1RE_1RA0LC_0RA0RC_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_04 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA0LB_0RE---_0LE0LF_1LE1RC_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_05 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA1RF_0RG0LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_06 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA1RF_0RG0LF_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_07 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA1RF_0RG1RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_08 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1RD_1RA0LE_0RA1LD_1LC1RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_09 : ~halts (TM_from_str "1RB1RD_1LC1LG_1LD0RA_1LE0RA_0LF0LB_1RC---_1LB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_10 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0RA_1RA0LE_0RB1LD_0LF1RG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_11 : ~halts (TM_from_str "1RB1RE_1LB1RC_1RF1LD_0RF1LE_1RA0LD_1RG1LC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE1LD_1RB1LB_0LF1RB_1LA1LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_13 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RE0LD_1LE0LB_1RA0RA_1LF1LG_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_14 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD0LE_0LC0RA_1RA0LF_0RC1LE_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_15 : ~halts (TM_from_str "1RB1RF_0LC---_1RG0LD_0RE1LC_1RF1LC_1LE0RG_1RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_16 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RG_1LE1LB_1RA0LD_1LE1RE_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_17 : ~halts (TM_from_str "1RB1RF_0RC1RC_1LD---_1RE1LF_0RA0LF_1RA0LG_0RD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_18 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LF1RA_1RG1LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_19 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LF0LD_0RA0LA_1RC1RG_1RA0LC_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_20 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD0RA_0LE1LB_1RC1LG_0LE0RD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_21 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0LF_1RE1RB_1LF0RG_0RA0LB_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_22 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD0RA_0LE---_1LG0LF_1RA0LG_0RB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_23 : ~halts (TM_from_str "1RB1RG_0LC---_0LE1LD_1LE0RF_1LF0LF_1RD0RG_0RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_24 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RD0LC_1RE---_0RF1RF_1RA0LB_0LE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_25 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LE1RD_0RA0RB_1RA0LF_0RA0LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_26 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0LF_0RE0RA_1LA---_1LA1LC_1RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_27 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0RF_1LE1LC_0RB1LA_0LG1LE_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_28 : ~halts (TM_from_str "1RB---_0LC1RE_1LG1LD_1RE1LE_1LC0RF_0LC1RB_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2546_29 : ~halts (TM_from_str "1RB---_0LC1RF_0RF0LD_1LE1LF_1LC1LA_1LD0RG_0LE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
