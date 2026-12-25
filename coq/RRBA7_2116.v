(* RRBA7_2116.v — 30 machine-checked BB(7) RRBA proofs (shard 2116) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2116_00 : ~halts (TM_from_str "1RB0LF_0RC1RE_0RD1LA_0LE1RG_1LA1RA_0LE1LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0RC_1LE0RD_0RB1LA_1LD0LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_02 : ~halts (TM_from_str "1RB0LF_1LC1LF_1LD1RC_1LA1LE_1LG0LD_---0RC_1RG0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_03 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LG0LD_1RE1LF_1LA0RB_1LE0RD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_04 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_1LE1LF_0LC1RB_1RF0RE_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_05 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LB1RD_1LE0RG_---0LF_0LA0LD_1RC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_06 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LB1RD_0LA1LF_1LG1LB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_07 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LF1LD_1LA1LE_1LG0LC_1RA0RF_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_08 : ~halts (TM_from_str "1RB0RC_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_09 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RC_0LA1LF_0RF1LG_1LB0LE_1RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_10 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LE_1RA0LF_1RC0LG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_11 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD1LD_1RE1LE_1LC0RA_0LE0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_12 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_1LB1RC_1LG0RA_1RB---_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_13 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD0RB_1LE1RF_0LA1LA_1RG0LE_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_14 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_1RA1RE_0LF0RC_1LA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_15 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LA1RC_0RB1LE_0LF0LA_0LG1RC_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_16 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RD0LB_1RE0RA_0LF1RG_1LA1LF_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_17 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD0RG_0RC0LA_1LF0LB_1LB---_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_18 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LC1LD_0RA0LE_0LB0LF_1LG1RD_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_19 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RC_1LG0RA_0LE---_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_20 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RE1LD_1LA0LB_1LF0LC_---0RA_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_21 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RA1LD_0LE1LE_0LF0LC_1RA1RA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_22 : ~halts (TM_from_str "1RB---_0LC1RF_0LD1LC_1LE1LF_0RB1RB_1LG0RE_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_23 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_1LC0LF_0RB0LC_1LG0RA_1RF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_24 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0LB1LD_0LA1RF_1RB0RG_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_25 : ~halts (TM_from_str "1RB---_1LC1RE_1RG1LD_0RB0LF_1RA1RF_0LB0LG_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_26 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RE_0RG0LE_0LA1LB_0LD0RC_1RG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_27 : ~halts (TM_from_str "1RB0LB_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_28 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1LE1LF_1RF0RG_---1RG_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2116_29 : ~halts (TM_from_str "1RB0LC_1RC0LA_1LD0RB_0LG1LE_1LF1LB_---0LD_0RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
