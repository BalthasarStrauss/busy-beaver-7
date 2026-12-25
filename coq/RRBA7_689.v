(* RRBA7_689.v — 18 machine-checked BB(7) RRBA proofs (shard 689) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_689_00 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LD_0LE1RF_1LF0LF_0RG0LB_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_01 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RE0LD_0RB1LA_0RF1RC_1LG0LC_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LF_1RB0RA_0LC0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_03 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1LE_0RG1LC_1LF0LD_1LD1RF_0RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_04 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_1LE1LB_1LA1RF_0RD0RF_1RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_05 : ~halts (TM_from_str "1RB0LB_0RC1LF_0RD0LE_1LE1RB_0RE1LA_1LG1RF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_06 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD1RA_0LE1LF_---1LA_0RF1RG_0RC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_07 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RD_1LE0RE_1RG1LF_0LA1RA_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_08 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RA_1LB0LE_0RC0LB_0LG---_1LA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_09 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD1RA_1LE1LA_0RF0LB_0RB0RA_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_10 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1RC_1LE1LB_0LA1LD_0LG1LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_11 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_0LB0LE_0LA1LF_1LG1LB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_1LE---_0RE0RF_1LA1RF_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_13 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RF_0LA0LC_0LD1LE_0RA1RE_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_14 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LF0LD_1LE1LG_1LF---_1RA1LD_0RC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_15 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RF_1LG0RA_1RC---_1RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_16 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0LB_0RE---_1LA1RA_0LG1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_689_17 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RF_1LE0LD_0RC0LA_1LD1RG_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
