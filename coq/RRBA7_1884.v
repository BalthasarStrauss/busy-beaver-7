(* RRBA7_1884.v — 30 machine-checked BB(7) RRBA proofs (shard 1884) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1884_00 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LF_0LC1RG_0RA0LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_01 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1LG_1LF---_0LC0LE_0LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_02 : ~halts (TM_from_str "1RB0RC_0LC0RC_---1RD_1LE0RD_1LG1LF_1RD0LC_0LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_03 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RA0LD_0LE0LG_1LC0RG_1RD---_1RE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE0LD_0LB0LG_0RA0RE_0LF1RA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_05 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RA_1LG1LE_1LD0LF_0LC0RB_1RE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_06 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD0LF_1LD0LE_1RB0LA_0RC1LF_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_07 : ~halts (TM_from_str "1RB1LB_1LC1RD_0RA1LD_1LE0RB_1RA0LF_0LG---_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_08 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RB_1RA0LE_1LA0LF_0LC---_1RC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_09 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RD1LC_---0RB_1LF1RE_1LA1LG_1RC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_10 : ~halts (TM_from_str "1RB1LE_1RC1LF_0LD0RB_0LG1LA_0RF---_0LC1LF_0RG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_11 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC1LE_0RF0RG_---1LG_1RE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_12 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LF1LD_0RE1LF_0RE1RA_0LG0LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_13 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE0LD_0RE1LE_0RA0LF_1LG1LC_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_14 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LG1LD_1LE0LD_0LF0LB_1RA---_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_15 : ~halts (TM_from_str "1RB1RD_0LC---_1LD0LC_0RE0RG_0RF1RE_1LF0LC_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_16 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RB_1LF1RA_1LB0LC_0LG0LD_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_17 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LF0LD_0RE0LB_1RA0LC_0RB0LG_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_18 : ~halts (TM_from_str "1RB1RG_0RC1LA_1LC0LD_0LE0LG_1LF0RE_0RA---_1RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_19 : ~halts (TM_from_str "1RB1RG_0RC1RA_0RD1RD_1LD0LE_0LF0LD_0RA0RF_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_20 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_1LE1RA_1RD1LF_1LC0LB_1RF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_21 : ~halts (TM_from_str "1RB---_0LC1LC_0LE0RD_1RE0RG_1LF0RA_1RD0LB_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_22 : ~halts (TM_from_str "1RB---_0LC1LE_1RD0RD_0RE1LG_1RF0LD_0LD1RE_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_23 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LG_0LE0LC_0RB1LF_0RD0RG_1RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_24 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RE_1RG0LE_0LA1LB_1LG0LD_0RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_25 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LF_1LE---_0RA1LC_1LG0LE_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_26 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RD0LB_0RA1RE_0RF0RC_---0RG_1LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_27 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LG_1RE0LA_0RF0RE_1RC0RB_1LE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_28 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE0LF_1LG0RB_1LG1RA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1884_29 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RE_---1LB_1RA1RG_1LC1LB_1LE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
