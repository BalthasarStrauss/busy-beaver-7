(* RRBA7_436.v — 16 machine-checked BB(7) RRBA proofs (shard 436) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_436_00 : ~halts (TM_from_str "1RB0LB_1LC1RC_1RA0LD_0LE0LG_1LF---_1RF0RG_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_436_01 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LA_1LE0RF_0RB0LA_0RE0RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_436_02 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LG1LD_0LE1LF_1LA---_0RA1LA_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_436_03 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0RF_1LA0RC_0LA1LB_0RG---_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_436_04 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RB_1LE1LF_1RC0RG_1LA---_1LA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_436_05 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RD0LB_1LB1RE_1LF1RG_---1LD_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_436_06 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RA_0LE0LD_0RF0LG_1RG0LC_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_436_07 : ~halts (TM_from_str "1RB---_1LC0RF_0LG0LD_0RE1LB_0RB1RE_1LG1RE_0LA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_436_08 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1RC_1LE1LF_0LA1RB_0LB0LD_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_436_09 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LA_0LG1RE_1LC1RE_0RB0LC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_436_10 : ~halts (TM_from_str "1RB1LG_1RC0LB_1LD1RF_0LA0RE_0RA0RC_0RC---_0LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_436_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0LD_0RD0RB_1LA1RB_1RE---_0LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_436_12 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1RC0LG_1RF0RF_1RA1RC_1LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_436_13 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD1LB_1RE0LC_1RF---_0RG0LC_1RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_436_14 : ~halts (TM_from_str "1RB---_1LC1RD_0RF0LD_1RE1LF_1RB0RA_0LG0RG_0RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_436_15 : ~halts (TM_from_str "1RB0LB_1LC0LG_---0LD_1RE1LB_1RF1RF_1RB1RD_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
