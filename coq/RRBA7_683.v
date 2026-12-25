(* RRBA7_683.v — 21 machine-checked BB(7) RRBA proofs (shard 683) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_683_00 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_0LE---_0RF1RE_0LF0LG_1LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_01 : ~halts (TM_from_str "1RB0LB_0LC1RC_1RA1LD_1LE0RG_0LF0LB_1LA---_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_02 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_0RD0LE_0RA1LF_0LD0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_03 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RF_0RB1LE_1RG1LA_---1RE_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_04 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RD1LB_0LG0RE_0LA0RF_---1RD_1LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_05 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LA_1RE1LE_1LC0RF_1RA0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_06 : ~halts (TM_from_str "1RB1LF_1RC1LC_1LD0RF_1LE1LB_0LA0LG_0LB1RE_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_07 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_1RG0RB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_08 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD0LE_1LE---_1LF1LG_0RF1LA_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_09 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RD1LC_1RF1RE_1RD0LC_1LA1LF_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_10 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LA_1LG0LE_1LC1LF_1LE0RB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_11 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LD1RG_0RE1LA_1RF0LD_0RB0LE_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_12 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF0LD_1LE---_1LF1LA_1LB1LE_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_13 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RF_0RE0RF_0LF---_1LG0LB_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_14 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD---_1LE0RF_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_15 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD1RA_1LB1LE_0RA0RB_0RG---_0RB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_16 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1RF_0RC1LE_1RA0LD_---0RA_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_17 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD---_1LE1LF_1LF1LD_1RG0LC_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_18 : ~halts (TM_from_str "1RB1RG_1RC1RE_0RD0RA_0LE---_1LF1RA_0RB1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_19 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RF_1RE---_0LC0RB_1LG1RB_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_683_20 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD1RF_1LE---_1RC0RB_1LG1RE_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
