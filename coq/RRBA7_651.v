(* RRBA7_651.v — 22 machine-checked BB(7) RRBA proofs (shard 651) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_651_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RG0LD_1LE0LC_1LA0RF_1RA0RG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_01 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE0LD_0LB0LB_0RA0RE_1LE0RC_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_02 : ~halts (TM_from_str "1RB---_1LC1LF_1LE1RD_1LB0RD_0LB0LA_1RF0RG_1LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_03 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1RD_0RE---_1LF0RC_1LG0LG_0RB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_04 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_0RE1LB_0LG1LF_0LA0LC_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_05 : ~halts (TM_from_str "1RB1LB_1LC1LF_1RD0RD_---0RE_1LB1RE_0LD0LG_0RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_06 : ~halts (TM_from_str "1RB1LC_0LC---_1LA1LD_1RE0LG_1RC1RF_1RD0RE_0LE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_07 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0LA_1LE---_0RF1LC_0RB0LG_0RG1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_08 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD0LG_1RD0RA_---0RF_0RB1RF_0LE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA0LF_1RA1LB_0RC---_1LE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0RD_1RF1LB_0LA0LC_---0RG_1RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_11 : ~halts (TM_from_str "1RB---_1LC1LC_0RG0LD_1RE0LB_1RF1RA_0LE1RD_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG0LD_1LA1LE_0RB0LF_1LE0LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_13 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD1RE_1LF1LC_0LA0LF_1RD0RB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_14 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA1RF_0RG1RA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_15 : ~halts (TM_from_str "1RB1LF_0RC1LD_0RD0RD_1RE1LA_1LD1RB_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_16 : ~halts (TM_from_str "1RB1RD_1LC1LC_0RF0LD_1RE0LB_1RA0RG_1RD1RC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_17 : ~halts (TM_from_str "1RB---_1LC0LF_1RD1LB_1RG1LE_0RA0RF_0LG0LC_1RE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_18 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1RA_0RE0LA_0LF0RF_0RA0LC_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_19 : ~halts (TM_from_str "1RB1RC_1LC0RB_1RE1RD_0RG1LE_1RA0LF_0RC0LD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_20 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD---_1LA1LE_1RF0LD_1RA1RE_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_651_21 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RF_1RE0RB_0LC---_1LG1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
