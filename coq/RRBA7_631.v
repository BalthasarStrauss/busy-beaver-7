(* RRBA7_631.v — 22 machine-checked BB(7) RRBA proofs (shard 631) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_631_00 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD---_1LE0RE_0LB1RG_0LA1LD_0RC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_01 : ~halts (TM_from_str "1RB1LF_0RC1LE_0RD1RC_1LA0RE_1LF0LB_1LG1LB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RB_1LE1LE_1LF0LA_1LG---_1LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_03 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD1LC_0LE1LG_1LF---_1RA0LD_0RB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_04 : ~halts (TM_from_str "1RB0LG_1RC0LD_1RD0RA_1LE1RA_---1LF_1LG1LA_0RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_05 : ~halts (TM_from_str "1RB0RC_1LB1LC_0RD1LF_---1RE_0RF1RA_0LA0LG_1LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_06 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LA0RE_1LC1LB_1RC1RF_0RG1RA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_07 : ~halts (TM_from_str "1RB---_0LC0RC_1LD1RC_0RF1LE_1LF0LD_1LA1LG_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_08 : ~halts (TM_from_str "1RB0LC_0LC1RA_0RC1LD_0LE1LG_0LF---_1RG0RG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_09 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD0LE_---1LE_1RF1LF_0RB0LC_1LA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_10 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_---1RB_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_11 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RG_1LA0RB_1LF---_0LA0LD_0RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_12 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_1LE0RA_1LB0LG_1LG1RA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_13 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD1RF_1LB0RA_1LC1LG_---0LG_1LE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_14 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LD1LB_1RG0LE_---0LF_1LG1LD_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_15 : ~halts (TM_from_str "1RB0LC_1LB1RA_0RD1LD_0LE1LG_0LF---_1RG0RG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_16 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD---_1RF0LE_1LF1LD_1RG0RG_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_17 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LB1RC_0LE0LF_---0RB_0LG1LA_1RB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_18 : ~halts (TM_from_str "1RB0LD_1LC1RA_---1LA_0RA1LE_1LC0LF_0LG1LF_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_19 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD0LE_1LB0RG_1LF1LC_1RA0RA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_20 : ~halts (TM_from_str "1RB0RG_1LC---_1RA1RD_1LE1LE_0RC1LF_1RG0LE_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_631_21 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LG1LA_0LC0RE_1RF0LE_0RB---_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
