(* RRBA7_2310.v — 20 machine-checked BB(7) RRBA proofs (shard 2310) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2310_00 : ~halts (TM_from_str "1RB---_1LC0LE_0LD0LB_0LE0RF_1RE1LD_0RG0RA_1LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_01 : ~halts (TM_from_str "1RB---_1LC1LD_1LF0RD_0LB1RE_0LB0RC_1LG0RE_1LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_---0LD_1LA1LG_1RF0RA_1RA0LD_1LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_03 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0RA_1LE1LB_0LA0LG_0LD0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_04 : ~halts (TM_from_str "1RB---_0RC1RG_0LD1LD_1RE1LE_1LC0RF_1RB0RG_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_05 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD1RA_0RE1RE_1RF0LC_1LA---_0RC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_06 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LC1RD_1LE1RG_0RG1LF_1RB0LE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_07 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0LE_1RA0LE_0RA1LF_1RF0LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_08 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LG0LD_1LE0RB_1LF1LD_1RB1LA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_1LB---_1LF1RG_0RE1LA_0LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0RD_0RF1LB_0LA0LC_---1RG_1RC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_11 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0RG1RE_0LF0RB_0RD1LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1RA_0LA1RE_0RB0RC_0RB0LE_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_13 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RA_1LA0LF_0RB0LF_1RE0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_14 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1RE_1LE0LF_1RB0LF_0RB1LG_1LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_15 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD0RB_1RA0LE_0RF0RB_1RF0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_16 : ~halts (TM_from_str "1RB---_1RC1LD_0LB1RG_0LA0LE_1LF1LG_1LB1LB_1LE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_17 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RG_0RF1LE_1RG0LD_1RF0RG_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_18 : ~halts (TM_from_str "1RB---_1LC1RE_0RF1LD_1RE0LC_1RG1RD_1RF0RA_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2310_19 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1RE0RB_1LF---_0RC1LA_1LF0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
