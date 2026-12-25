(* RRBA7_769.v — 25 machine-checked BB(7) RRBA proofs (shard 769) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_769_00 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA1RC_1LE0LG_1LF0LA_0RC0LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_01 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RB0LD_0RE1LF_1RC---_0LG0RD_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_02 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1LB_1LE1RF_1LF1LF_1LA0LG_0RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_03 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1LA_1LA0RG_1LF1LC_0LC---_1LE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_04 : ~halts (TM_from_str "1RB0LG_1LC0LB_1LD1LA_1RE0RF_1LB1RF_1LB0RD_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_05 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD0LC_1LA1LG_1RF0RE_1LC1RB_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_06 : ~halts (TM_from_str "1RB1RD_0LC1RG_---1LD_1RA1LE_0RG0RF_1RF0LA_1LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_07 : ~halts (TM_from_str "1RB---_1LC1RD_1LD0LD_1RE0LF_1RB0RA_0RC0LG_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD---_1LA1LE_0LF1LC_0RF0RG_1RF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LA0LE_1LF---_1RA0LG_0LC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_10 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_0LC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_11 : ~halts (TM_from_str "1RB0RF_1LC---_1RE0LD_0RE1LC_1RA1RC_1LB1RG_1RD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_12 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RD_0LE---_1RA0LF_0RD1LE_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_0RD1RE_1LB1LG_0RF---_1LA1RA_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_14 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD1LC_1LE1LF_1LA---_0RB1LA_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_15 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RC1LA_1RA0LC_1RA1LF_1RG1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_16 : ~halts (TM_from_str "1RB1RB_1LC0RE_0RA1LD_1RE0LC_1RF1RD_1LE1RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_17 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1RE_1LC1RG_1RC0LF_0RA1LE_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_18 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD1RB_1RE1LF_1LF0RG_---1LA_0RB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_19 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA1LD_1RE0LC_1RA1RD_1LC---_1LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_20 : ~halts (TM_from_str "1RB---_1LC1RF_0RB1LD_1RE0LC_1RG1RD_1RA0RE_1RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_21 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RD_1LE0RG_0RF1LA_1RF0RB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_22 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD1LG_1RE1LF_0RF0RA_1LC---_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_23 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA---_1LA1LE_0RA1LF_1RG0LE_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_769_24 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RE_1RE---_1LF0LF_0RG1LA_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
