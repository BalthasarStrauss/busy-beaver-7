(* RRBA7_2534.v — 30 machine-checked BB(7) RRBA proofs (shard 2534) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2534_00 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RD0LB_---0RE_0RA0RB_1RE0LG_1LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_01 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RB_1LA1LC_0LD0RD_1LB1LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_0LE---_0RC1LB_1RD1LE_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_03 : ~halts (TM_from_str "1RB0LG_1LC---_1LE1RD_0LE1RC_0RG1LF_1LB0LA_0RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0LB_1RA---_1RF0RF_1LA0RA_1LF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_05 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD0RC_1RF1LE_---1LB_1LG0RB_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_06 : ~halts (TM_from_str "1RB0RA_0LC0LE_0LD1LC_1RD0RA_1RC1LF_1LG---_0RD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_07 : ~halts (TM_from_str "1RB0RA_0RC0LD_0LD1RG_0LE0LF_1RC1LC_1LE---_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_08 : ~halts (TM_from_str "1RB0RB_0LC1RA_1RB1LD_1RB0LE_1LC1LF_1LE0RG_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_09 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RA0LB_0LE1RF_1LG1LD_0RA1RC_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_10 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LA1LD_1RA0LF_1RF1RD_1LG0LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_11 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LA1LD_1RA0LG_1RF1RD_1LF1LC_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_12 : ~halts (TM_from_str "1RB0RC_1LC---_1RF1RD_1RC0LE_0RG1LD_1LE1RE_1RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_13 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LE1LD_0LB1LG_1RA1LA_0RA1LB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_14 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RE0LD_0LE0LF_1RA0RA_1RE1LG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_15 : ~halts (TM_from_str "1RB0RC_1LC1RA_0LD1LC_1RE1LA_0RF1LG_---0RG_1RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_16 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD0RF_1RB0LA_1LC1LB_1RD1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_17 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD0RA_1LB0LA_1RA1LF_1LG1LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_18 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LG0RA_1LE1RC_1LA1LB_---1LD_1RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_19 : ~halts (TM_from_str "1RB0RD_1LC1LA_0LF0LD_1LE0LC_1RA0RG_1RD1RE_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_20 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD1LB_1RE1LF_0RA0RC_0RG0LD_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_21 : ~halts (TM_from_str "1RB0RE_0LC---_0RG1LD_1RE0LC_1RF1RD_1LC1RC_1RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_22 : ~halts (TM_from_str "1RB0RE_1LC---_0RF0LD_0LE1LD_1LC0RC_0LG1RG_1RE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_23 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_0RA0RG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_24 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_0RG0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_25 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_1RG0LA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_26 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0RA_0LB1LE_1RC1LC_0LC0LA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_27 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1RD_0RF1LE_1RG0LD_1RA1LC_1RC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_28 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF0LD_0LE0LA_1LF0LB_1RB0RA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2534_29 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LE1RD_0RA0RB_1RA0LF_0RA0LD_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
