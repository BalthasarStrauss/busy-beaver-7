(* RRBA7_786.v — 17 machine-checked BB(7) RRBA proofs (shard 786) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_786_00 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0LA0LE_0RB1LD_1LC---_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_01 : ~halts (TM_from_str "1RB---_0LC1RE_1LD0LB_0LE0LF_1LF0RB_1LG1LE_1RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_02 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE0RC_1RC0LG_0RF1RB_0LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_03 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LE0RD_1RC1LG_1LD0LF_1LB---_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_04 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD1RG_1LA1RB_0RF0LC_0LC0RB_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_05 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD1RG_1LB1LE_0RD1LF_1RA0LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_06 : ~halts (TM_from_str "1RB---_1LC1RC_1LE0RD_0LF1RC_1LF1LC_1LG1LA_0RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_07 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RE_1LF1LC_0LG1LF_0RB0LA_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_08 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RG_0RA1LE_1RF0LD_1RA1RE_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_09 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0LF_0RE1LA_1LB---_1LG1LC_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_10 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LD_1LE1RA_1RG0LF_0LG1LE_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_11 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1RB_0LA0RE_0LD0RF_1LE0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_12 : ~halts (TM_from_str "1RB1RG_1RC1RE_0RD0RA_0LE---_1LF0LA_0RB1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RF_0LA0LE_1LD1LF_0RB0LA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_14 : ~halts (TM_from_str "1RB---_0LC1RE_0LG1LD_0RB1LA_1LF0RC_1LD1LE_1LG0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_15 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LA0RD_0RA1RC_1LF---_1LB1LG_1RC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_786_16 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0RA_0LB---_1LF1RA_0RB1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
