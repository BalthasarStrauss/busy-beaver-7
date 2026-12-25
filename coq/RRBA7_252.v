(* RRBA7_252.v — 21 machine-checked BB(7) RRBA proofs (shard 252) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_252_00 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0RG_1LE0LA_1LF0RC_0RB0LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_01 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_0RE1LF_0RA1RE_1RC0LG_0LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_02 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_1RE---_0RB0LC_1RG1RD_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_03 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD0LF_1LE0LA_---1LA_0RG1RG_1RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_04 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LA1LD_1LE1LF_1RA0RA_0LG0LC_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_05 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_0RD1RE_1LF1RB_0RA1LB_1LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_06 : ~halts (TM_from_str "1RB1RA_1RC1LA_1LD0LG_0RE0LD_1LC0RF_0RA1RF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_07 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0LD_0LF0LB_1LA1RA_1RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_08 : ~halts (TM_from_str "1RB1RC_0RC0LF_1LB0RD_0RE1RA_1LF---_1LC1LG_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1LA_1LC0RD_0LC1LF_1RF0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_10 : ~halts (TM_from_str "1RB1RA_1RC1LC_1LD1LE_---0LE_0RG1LF_1LG0LB_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_11 : ~halts (TM_from_str "1RB1RB_1LC1RA_0LE0RD_0LG0RB_1LF---_0RA1LD_0LC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_12 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LD0RB_1RA0LE_0RA0RB_1LC1RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_13 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RF_0RB1LE_1RB0LD_0LB0RG_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_14 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD0LG_1RE1RB_1LF1RE_---1LC_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_15 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RA1LB_1LE0RA_1LF1RF_---1RG_1RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_16 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0LE_0RA1LE_1LF1LA_1LG1RC_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_17 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LA_1LG1LE_1LC0RF_---0RG_1RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_18 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LE1RD_0RB---_0RA0LF_1LA0RB_0LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_19 : ~halts (TM_from_str "1RB---_1LC0LE_1RF0LD_1RE1LB_0RF0LC_0RB1RG_1RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_252_20 : ~halts (TM_from_str "1RB---_1LC0RF_0RA1LD_1RE0LC_1RB1RD_0LA1RG_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
