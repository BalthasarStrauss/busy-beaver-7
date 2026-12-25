(* RRBA7_333.v — 19 machine-checked BB(7) RRBA proofs (shard 333) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_333_00 : ~halts (TM_from_str "1RB---_0LC1LC_1LE1RD_0RE1RA_1RF0LG_0LB0RC_0LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_01 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LD0LB_1LG1LD_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_02 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA1LG_1LC1RD_1RB0LF_0RB---_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_03 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0RC_1LF---_0LC0LE_1LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_04 : ~halts (TM_from_str "1RB1LF_0LC1RG_1LC0LD_1LE1LG_1RE1LA_0RG---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_05 : ~halts (TM_from_str "1RB1LB_0RC---_0RD0RB_1RE0LG_1LF0LE_0RA0LD_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE1LG_1LA0LF_0LC1LA_1LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_07 : ~halts (TM_from_str "1RB0LE_0RC0LD_0RD1RC_1LD0LA_1LF0RE_0LB1LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_08 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LD_0RE1LF_1LF0LC_0RB0LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_09 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RD_0RE---_1LA1RA_1RE1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_10 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD1LE_1LE1RD_1LF1LA_---0LB_1RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_11 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD1RB_1LE1LD_0RF1LA_0LG0RC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RA_1LA0LE_1LB0LF_---1LD_1RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_13 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RE_0RB1LA_0LB1RF_1RG1RB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_14 : ~halts (TM_from_str "1RB0RF_0LC---_1RG0LD_0RE1LC_1RF0LE_1LD0RG_1RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_15 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_0LA---_1RD1LF_0RC1LB_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_16 : ~halts (TM_from_str "1RB1RA_0LC0RA_0RE1LD_1LE0LG_1RF0LB_0RB0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_17 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD---_0RF1LE_1RA0LD_1RF0RA_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_333_18 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LG1RD_1LA1LF_1RB0LF_1LD0RB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
