(* RRBA7_588.v — 13 machine-checked BB(7) RRBA proofs (shard 588) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_588_00 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1RF_0RE0LA_1RF---_1LA1RB_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_588_01 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RE_0LB0RC_0RC1RB_0LG0LC_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_588_02 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0LA_1LE1LC_1LF0LD_1RB0RB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_588_03 : ~halts (TM_from_str "1RB0LE_0RC1RG_0RD1LA_1LE0RB_0LF1LC_1LA---_0RG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_588_04 : ~halts (TM_from_str "1RB1LA_0LC1LF_1LG1LD_0LE0RF_1LA0LB_1RC1RF_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_588_05 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LA1LB_0LF0RE_1RF---_1LC1RG_1RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_588_06 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RC_0LA1LF_0RC---_0LE0LB_0LD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_588_07 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LG0LD_1RE0LC_0LA0RB_0RE1LE_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_588_08 : ~halts (TM_from_str "1RB1LB_1LC0RD_0RF1LA_0RG1RE_0LF0RC_---1LG_0LA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_588_09 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0LF_1LE0LA_---1LA_0RG1RG_1LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_588_10 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD---_0RE1RE_1RA0LF_0LF1LG_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_588_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RA_0RA1LE_1RF0LD_0RG1RE_1LF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_588_12 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1RF_0LB1RG_0RD1LB_1RA1RB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
