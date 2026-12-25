(* RRBA7_128.v — 30 machine-checked BB(7) RRBA proofs (shard 128) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_128_00 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LE1LD_0LC0RG_0RB1LC_1RD1RA_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_01 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1LF_1LE0LG_0RF1LA_1LG1RF_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_02 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RB1LD_1LB1LE_1LG0LF_1RC1LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_03 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LA_1LF1LE_1LA1LC_0LB---_0LF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE0LD_1LE1RE_1RB1LF_0RD0LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_05 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LD0LB_0RE0RF_---0RA_1LG1RE_1LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1RD1LE_1LF0LC_1LA0RG_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_07 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RD_1LE1RD_0LA1LF_1LE0LE_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_08 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LF0LD_1LE0LC_1LB---_0RA1RG_1RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RF0LD_1LE0LF_0LB1LB_---0RB_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_10 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RB_1LF1LE_0RA0LC_1RE0LC_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_11 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RD_0RF0LE_0LA0LC_1LE1RA_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_12 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0LB_0LE1LD_0RA1LF_0LD---_1RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_13 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RF_1LA1RE_0LA0LB_0RC1LC_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_14 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LD0RE_1LF1LC_0LD1RC_0LG0LA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_15 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LE1LD_1LA---_1RG1RF_1LC0RE_0LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_16 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LB1RC_1LE0LF_---0LA_0LG1LA_1RB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_17 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RD0RD_---0RE_1LA1RE_1LD1LG_0RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_18 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RG1LA_---1RE_1RF1RB_0RB1LG_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_19 : ~halts (TM_from_str "1RB1LB_1LC1RD_0RA1LD_1LE0RB_1RD0LF_0LG---_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_20 : ~halts (TM_from_str "1RB1LB_1RC0RG_1RD0LB_1LE0LF_0LF0LE_1LA0LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_21 : ~halts (TM_from_str "1RB1LB_1RC1RB_0LD1RG_---1LE_0LG1LF_0LA0LC_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_22 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD0RF_1LA1LG_0LD0LA_0LD0RE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_23 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD1LG_1RE0LC_---0RA_1RE0RD_1LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_24 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LG1LD_1LE0LF_0RD---_0RG1LA_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_25 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD0RF_0LE0RB_1LA1LF_1RD0LA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_26 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_1LA---_0RF0LA_0LG0LF_0RG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_27 : ~halts (TM_from_str "1RB1LE_1LB1LC_1LA1LD_0RE0LC_1RD1RF_0RG0RA_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_28 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LG0LD_1RE0RA_0RE0LF_1RB---_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_128_29 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LG1RD_1RE1LD_---0RB_1LG0RF_1LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
