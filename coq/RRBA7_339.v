(* RRBA7_339.v — 21 machine-checked BB(7) RRBA proofs (shard 339) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_339_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LD_1LE1LA_1RF0RG_---1RG_1RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_01 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LE0LD_0LC0LF_0RA1RE_0RE1RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_02 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_1LE1RA_1LF0LE_0LG1LC_1RB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_03 : ~halts (TM_from_str "1RB1LF_0RC---_1LC1LD_1RE0LF_0RF0RA_0LD0LG_1RD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_0RE---_0LE0LF_1LG1RC_0LF0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_05 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LD1LD_1RA0LE_0RF0LC_0RB---_0RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_06 : ~halts (TM_from_str "1RB0LC_0RC0RA_1RD0LF_0RE0RD_1LE1RF_1LD1LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_07 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE1RD_1LA1RA_1RF1LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_08 : ~halts (TM_from_str "1RB1RF_0RC1LB_1LD1LE_1LC---_0RA1LG_1RA0LB_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_09 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD0LC_0RE1LG_1LC1RF_0LF0RA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_10 : ~halts (TM_from_str "1RB1RA_0LC1RE_---1LD_0LE1LF_0RF0RA_0LG0LB_1RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_11 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_0LE1LE_0LB0RA_1RB0RC_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_12 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1LG_0RE0LD_1RF---_0RA1RA_0LF1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_13 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LB_1RA1LG_0LD0LF_---0RA_0RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_14 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1RG_0RF1LE_1RA0LD_1RF0RA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_15 : ~halts (TM_from_str "1RB1RE_0LC0LD_1LD1LC_0LE1LF_0RA1RG_0RA0LB_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_16 : ~halts (TM_from_str "1RB---_1LC1LF_0RD0LC_1RE1LD_0RB0RF_1RG0LB_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_17 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE1LE_1LA1RA_0RC1LG_0RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_18 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_0RE1LC_1RF0LD_1LE0RA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_19 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1LB1LE_0LF0LB_1LG1LE_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_339_20 : ~halts (TM_from_str "1RB1RB_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LG0LE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
