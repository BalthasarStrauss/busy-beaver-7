(* RRBA7_239.v — 16 machine-checked BB(7) RRBA proofs (shard 239) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_239_00 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1RB_1LE0LA_0LC1LF_1RF0RC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_239_01 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1RC_1LF1LE_1LA0RE_0LC1RG_1LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_239_02 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1LE_0LA---_0RF0LG_1LC1RF_1LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_239_03 : ~halts (TM_from_str "1RB1LG_0RC0RF_0LD1RD_1LE0RB_0RA1LF_0LA---_0LE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_239_04 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0LC_1LE0RA_1RF0RB_1RG1RA_1LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_239_05 : ~halts (TM_from_str "1RB0LE_1LC1RB_---1LD_0RA0LG_0LF0LB_1RD0RD_1LD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_239_06 : ~halts (TM_from_str "1RB0RD_0RC1LD_1LB1RC_1RE0LE_0LA1LF_0LG1LB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_239_07 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD1RG_0LE0LF_---1LF_0LA1LD_1RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_239_08 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LF1LB_1RA1RG_0LA0RE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_239_09 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_1RF1LB_1LF1LG_1RC0LC_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_239_10 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LE_0LC0RB_0LA1LF_1LD1LC_0LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_239_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RB_1LG1LE_0LF0LA_0LA1RA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_239_12 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1LG_0LE0RA_1RA0LC_1RC---_1RE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_239_13 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RE_1LG1LC_0LG0LF_0RB0LD_1LF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_239_14 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD1RG_1LE1RA_0RE1LF_1LB0LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_239_15 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_1LE0RB_1LB1LA_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
