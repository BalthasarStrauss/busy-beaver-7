(* RRBA7_536.v — 20 machine-checked BB(7) RRBA proofs (shard 536) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_536_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LF_1LA1RB_1RF0LA_1LC0RE_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_01 : ~halts (TM_from_str "1RB1RA_0RC0RA_1RD1LF_0LD0LE_1RF0LC_1LG1LA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RF_1LA1RD_0RD1LF_0LB0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_03 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1RC1LA_1RF---_1LB0RF_0LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_04 : ~halts (TM_from_str "1RB1LE_0LC---_0RC1RD_1LA1RE_1LF0RG_1RE0LB_1LD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RC_0LE1LG_0RF0RC_1RE0LD_1LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_06 : ~halts (TM_from_str "1RB0RB_0RC---_1LB1LD_0RE0LF_1LC1RE_1LD1LG_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_07 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LF0RD_1LE1RD_0LA1LB_1RA0LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_08 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RC_0LF1LE_1LG0LD_0RB1LA_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_1LB0LC_1RF1RB_---1RE_0RC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0RD_0LB1LE_0LD0RF_0RA---_0LG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_11 : ~halts (TM_from_str "1RB0LE_0LB1LC_1LD1RF_1RA0LC_1LG1RD_0RC0RA_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_12 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RD0LD_0RE0LC_1RA0LF_1RE1LA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_13 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LC0RD_0LA0RA_0LF0LA_0LG1RA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA1LG_0RG0LF_0LC1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_15 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA1LD_0LE0LD_0LC0RA_1RD1RG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_16 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD0LF_1RE1RB_1LF---_0RA0LB_0LG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_17 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD---_1LE1LD_1LF0LE_0RG1LF_0LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_18 : ~halts (TM_from_str "1RB1RF_0RC1RD_1RD---_1LE0RA_0LG1LF_1RA0LE_1RE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_536_19 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD---_0RA1LE_1RF0LD_1RA1RE_0LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
