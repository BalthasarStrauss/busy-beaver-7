(* RRBA7_1246.v — 24 machine-checked BB(7) RRBA proofs (shard 1246) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1246_00 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LE1RB_0RA1LF_1RG0LE_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_01 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD0LG_1LA1RB_1LF1RE_---1LC_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_02 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LB1RA_0RF1LE_0LA1LG_1RG---_0RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_03 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD1RA_1LE---_0RG0LA_0LF1LE_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_04 : ~halts (TM_from_str "1RB0LF_1RC1LD_0LB1RG_---0LE_1LF1LG_0RA1LB_1LE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_05 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RA_1LE1RG_0RD1LA_---1LE_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_06 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1RB_1LE0RC_1LC1LF_0RD0LG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_07 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LF_1LE0RB_1LA1LD_1LG---_1LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1LB1LG_0LF0LB_0LB1LE_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_09 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD0LF_1LB0RG_1LC0RF_0LD1LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_10 : ~halts (TM_from_str "1RB---_0LC1RF_1LC0LD_1LE1LF_0RB1LA_1LD0LG_0RE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_11 : ~halts (TM_from_str "1RB0LE_0LC1RE_1LG1LD_0RD1LA_1LF0RB_1LD1LE_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_12 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_1RA1RE_0LF1RB_1RD1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_13 : ~halts (TM_from_str "1RB1LF_0LC1RG_1LF1RD_1RE0LA_1RC0RC_0RB0LD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_14 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RA_1LA0LE_0RF1LB_1RG---_0RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_15 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RE0LD_0RE1LG_0RF---_1RB1RF_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_16 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA1LD_1LE0RG_0RB0RD_1LC1RE_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_17 : ~halts (TM_from_str "1RB1RF_1LC---_0RF1LD_1RE0LC_1RA1RD_1LC1RG_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_18 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD1RA_1LA0RD_0RG1LB_0RA0LE_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_19 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RA_1LE1RG_0RD1LA_---1LE_0RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_20 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LG1LD_1RB0LE_1LF0RB_1LA1LE_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_21 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD---_0RA1LE_1RF0LD_1RA1RE_1LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_22 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RG_0LE1LA_1LF1RF_0RE0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1246_23 : ~halts (TM_from_str "1RB---_0LC1RA_0LG1RD_1RE0RF_1RF0RB_1LC1RD_1LE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
