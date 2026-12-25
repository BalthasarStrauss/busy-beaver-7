(* RRBA7_549.v — 18 machine-checked BB(7) RRBA proofs (shard 549) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_549_00 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RC_1LA0RC_1LF1LD_0LA1LG_0LF0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_01 : ~halts (TM_from_str "1RB0LD_1RC0LA_1RD1RA_1LE1LB_0RG0LF_1RG0LE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_02 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LE1LD_0RB0LE_0LF1RA_0RA1LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_03 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD1LA_1LD1RE_0RF1LF_1LA1RA_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_04 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RF1LD_1LA0RE_0LA0RC_1LA0RF_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_05 : ~halts (TM_from_str "1RB0LA_0LC0RA_1RG1LD_1LE0LE_1LA1LF_0LG---_0RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_06 : ~halts (TM_from_str "1RB0RE_0RC1RF_1RD0LD_0LE0RA_0LA1LD_0RG---_1LG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_07 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE0RC_1RC0LG_0RF1RB_0LC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_08 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1RC_1LE1LA_1LF1LG_1RB---_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_09 : ~halts (TM_from_str "1RB1RA_1RC0RB_0LD1RC_0RA0LE_1LG1LF_1LE1LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_10 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD0RA_0LD0LE_1RA0LF_0RB1LE_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_11 : ~halts (TM_from_str "1RB1RG_0RC0LE_0RD1RA_1LD1RE_0RC0LF_1LB1LA_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_12 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0LG_0RF0LE_1RA1LC_1RG0RA_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_13 : ~halts (TM_from_str "1RB0LB_1LC---_0LG0RD_0LF1RE_1RD1LC_0LA1LE_1LF0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_14 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA---_1LA1RA_0LA1LF_0RG0LB_0RD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_15 : ~halts (TM_from_str "1RB1RD_0LC1RG_1RF1LD_1RA0LE_0RC0RB_0LC0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_16 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LA1LD_1RB0RG_1LF0RB_1LC1LE_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_549_17 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RD_1LE1RF_0RD1LA_0RG0RB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
