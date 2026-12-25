(* RRBA7_282.v — 24 machine-checked BB(7) RRBA proofs (shard 282) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_282_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RC1LA_0LG0LC_0RF1LD_0RB1RF_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_01 : ~halts (TM_from_str "1RB---_1LC0RB_0RD0RC_1LE1RD_1LB1LF_1LA1LG_1LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_02 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0LG_1LE1LC_1RF0RA_---1RB_1LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0LE1LE_0LC0RB_0LA0LD_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_04 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RE_1LG1LC_0RB0LF_---0LD_1LA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_05 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RB0LD_1RA1LF_0LD0RA_1LA0LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_06 : ~halts (TM_from_str "1RB0LB_0LC1RC_0RG1LD_0LE1LF_0LF---_1RA1LA_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_07 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RG0LD_0RE0LB_0RA0RF_1RC---_1RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_08 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_1LE0RF_0RC1LA_1LE---_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_0RD1RE_1LC1RF_0RG0RE_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_10 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LD1RB_1RG0LE_---1LA_0LG0RF_1LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_11 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LB1RD_0RE---_1LA1RA_0LB1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_12 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_---1LE_0LA0LF_1LE1LD_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_13 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1LG0RA_1LC1LD_0LD1RC_1LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_14 : ~halts (TM_from_str "1RB1RA_1LC1RA_0LG0LD_1LE1LF_1RE0RA_0RE0LC_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_15 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0RE1LC_1RF0LD_0RA0LE_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_16 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD0LE_1LC0RA_1LA1LC_0LC---_1RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_17 : ~halts (TM_from_str "1RB---_0LC1RD_0RB1LA_1LE0RF_1LC1LD_0LG1RD_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_18 : ~halts (TM_from_str "1RB---_1LC1LG_1RD1LD_0LE1RG_1LF1RC_1LA0LB_1LB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_19 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1LC_1RF1LE_---0LF_1RA0RB_0RB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_20 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RE_1LF1LC_0LG0LF_0RB0LA_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_21 : ~halts (TM_from_str "1RB---_1LB0RC_1RE1RD_1RC0LF_1LF0RG_0RA1LD_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_22 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RB1LD_1RE0LG_1RA0LF_0RF1RE_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_282_23 : ~halts (TM_from_str "1RB0LC_1RC1RE_0RD1LF_1LE---_1LA1RA_0RG1LA_0RE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
