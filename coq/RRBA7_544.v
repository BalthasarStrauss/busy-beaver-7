(* RRBA7_544.v — 23 machine-checked BB(7) RRBA proofs (shard 544) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_544_00 : ~halts (TM_from_str "1RB---_1LB1LC_0RD0LG_1RE1RD_1LF0RB_1LA0LC_1RE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_01 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD---_1RE1RA_1LF0RD_0RE0LG_0LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_02 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LE1LD_1RE0LG_1LA0RE_0RB0LA_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_03 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_0RC1LE_0LF0LF_0RB0LG_0LB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0RD_1LG1RC_0LF---_0RF1RD_1LG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE0LD_0RB1LA_1RF0LG_1LD0LD_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LD_1RE0LG_1RA0LD_0RC---_0RE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_07 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LA1RA_1RE1LF_1LB1RF_0RE0RG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_08 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LC_0RE1LF_0RA1RE_1RB0LG_0LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1LF_0RE0LA_0RA0RF_1RA0LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_10 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1LC_0LA0RA_0LD0LF_---1LA_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_11 : ~halts (TM_from_str "1RB0LC_1LB1RA_---1LD_0RB0LE_1LA1LF_0LG1LF_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_12 : ~halts (TM_from_str "1RB0RC_0LC0LE_0RD1LB_1RA1LA_1LF1RC_1LC1LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_13 : ~halts (TM_from_str "1RB0RC_0LC0LE_1RC0RD_1LB1RD_---0LF_1RG1LF_1RB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_14 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD0RA_1LE0RA_1RD0LB_1LC1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_15 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD0LG_1LA1RB_1LF1RE_---1LC_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_16 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LD1RC_1LA0LE_0RA1LF_0LB1LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_17 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_1RG0LE_1LB1LF_0LC---_1LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_18 : ~halts (TM_from_str "1RB1RC_0RC1LG_0LD0RD_1RE0LB_1LF0RB_0LA0LE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_19 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RF1LD_1RA0LE_0RC1LD_---0RA_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_20 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1LB_1RA0LD_---0LF_0LG1RB_1LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_21 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1LG_1RF1LE_---0LF_1RB0RB_0RB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_544_22 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RF_0RE1LA_1RE0RB_0RG0RA_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
