(* RRBA7_401.v — 16 machine-checked BB(7) RRBA proofs (shard 401) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_401_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD1LF_1LE0RA_0RC0LE_1RF1LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_401_01 : ~halts (TM_from_str "1RB---_1LC0RB_1LE0LD_1LA0LF_1RG0RF_0LC1RB_1LD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_401_02 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LB1RC_0LE0LF_---0RB_0LA1LG_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_401_03 : ~halts (TM_from_str "1RB---_1RC1RE_1LC0LD_0LE1LD_0LF1LF_0RG0RA_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_401_04 : ~halts (TM_from_str "1RB---_1LC0RE_0LA1LD_1RB0LF_0RB1LD_1LG0LE_0RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_401_05 : ~halts (TM_from_str "1RB1RC_1LC1RC_1RG0LD_1LE1LF_0RF1LC_---0RC_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_401_06 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF0LD_1RE1LE_0RB1LA_1LE0RG_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_401_07 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_1RF1LB_1LF0LG_1RC0LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_401_08 : ~halts (TM_from_str "1RB0RB_1LC1RE_0RD0LB_1LF0RE_0LD1RA_1RF1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_401_09 : ~halts (TM_from_str "1RB0LG_0RC0LG_1RD1LF_1LE0RA_1RE0LC_0RB1RF_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_401_10 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RA_1LA1RA_0LF0LE_0LA0RG_1RF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_401_11 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RE_0RB1LA_0LB1RF_1RG0LB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_401_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD1LD_1LE0RA_0LC1LC_0LD0LG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_401_13 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RG_0LE1LA_1RF1RF_0RE0RB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_401_14 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LG1LD_1LE0RB_1LF1LD_0RF1LA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_401_15 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD---_1LE0RA_0RC1LF_1RA0LE_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
