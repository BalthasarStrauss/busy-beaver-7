(* RRBA7_941.v — 30 machine-checked BB(7) RRBA proofs (shard 941) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_941_00 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RD0LC_1LE0RA_1LF0LB_1LB1LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_0LB0LE_0RF0LC_1RG---_1LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LA1LD_0LE0LC_1RF1LC_1RA1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_03 : ~halts (TM_from_str "1RB0RB_0RC0LG_1RD0LF_1LE0RA_1LF0LE_1LC1RC_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_04 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RA_0LF0LE_0RB0LD_0RE0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_05 : ~halts (TM_from_str "1RB---_1LC1RG_0RE0LD_0RB1LE_0RF0LF_1RG0LC_1RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RB_0LD0RG_1LB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_07 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1RF_1RG1RB_0LC1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_08 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RA0LD_1RC0LG_1RF---_1RA0LB_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_09 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RA---_1RD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_10 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LE1LD_1RB0LA_0LC0LF_1RG0RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_11 : ~halts (TM_from_str "1RB1RC_0LA1RA_1LD0RE_1LA1LE_1RF0LD_1RG1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_12 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RE_1LE1RC_0LB0RE_1LG1LD_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_13 : ~halts (TM_from_str "1RB0LC_0RC1LA_0RD0LG_1RE---_1LB1RF_1RD1RC_0LD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_14 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD1LA_0LD1RE_0RF---_1LA1RA_1LF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_15 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0LE_1LE1LF_0RD0LC_1LA1LG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_16 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_0LA1LB_0LF1LG_1RB---_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_17 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LA0LD_0RE---_0RA1LG_1LB1RF_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_18 : ~halts (TM_from_str "1RB1LB_1LC1LE_1LA0LD_1LC0RE_0RG1RF_---0RD_0LG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_19 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_1RE0LB_1RB0LC_1RG0LG_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_20 : ~halts (TM_from_str "1RB1RB_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_21 : ~halts (TM_from_str "1RB---_1LC0RB_1LE0RD_1RC1LA_1LG1LF_1LD1LD_0LC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_22 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD1RG_0LD1LA_0RF1RD_1RF0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_23 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LB1RC_0LE0LF_---1LA_0LA1LA_0RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_24 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0RE0LF_---1LC_0LA1LG_0LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_25 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LE1LD_0LB1LG_1RA1LA_0RA1LB_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_26 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RA1LD_0LE1LG_0LF0LC_1RC1LC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_27 : ~halts (TM_from_str "1RB1RF_1LC0LD_---1LD_1LE0LA_1LF0RA_1LG0RA_1RF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_28 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RD0LD_0RE1LF_1RF0LC_1RB0LE_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_941_29 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LD1LB_0RE1LG_1LA1RB_0LE1LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
