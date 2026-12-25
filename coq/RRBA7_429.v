(* RRBA7_429.v — 18 machine-checked BB(7) RRBA proofs (shard 429) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_429_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_0RB1RC_0RF---_1LG1LF_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_01 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LD0LC_1RE0RE_1RA0RF_1RE1RF_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_02 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_03 : ~halts (TM_from_str "1RB0RF_0LC0RD_---1LD_0LE1LE_0LF1LA_1LG0RA_1RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_04 : ~halts (TM_from_str "1RB---_1LC1LF_1LD0RD_0RF1LE_0RB1RG_1RE1RA_0LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_05 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RA_0LE0LD_0RF0LG_1RG1RB_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_06 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1RC_0RB1LE_0LF0LA_0RG---_1RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_07 : ~halts (TM_from_str "1RB0LC_1LA1RA_0LD1LF_0RE---_0RF1RA_1RE0LG_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_08 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_0LE0RE_0RF0RB_1RF1RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_09 : ~halts (TM_from_str "1RB0LG_1RC1RC_0LD1LF_0RD1RE_1LC1RF_1LA0RE_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_10 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0LB_1LE1RC_1RD1LF_0RB1LG_0LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_11 : ~halts (TM_from_str "1RB0LC_1LB1RA_0RA1LD_0LE1LG_0LF---_1RC0RC_0LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_12 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_1LF0LF_0RC1LG_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_13 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA0LE_0RB1LF_0LG0LA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_14 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LA1RD_1RE0LF_1RC0RC_1LE0RB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_15 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LB1RC_0LE0LF_---1RA_0LA1LA_0RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_16 : ~halts (TM_from_str "1RB0LF_0RC0LF_0RD---_1RE1LE_1LD1RA_1RC0LG_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_429_17 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LD_1LA1LB_1LE1RF_0LG0RB_1LB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
