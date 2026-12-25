(* RRBA7_444.v — 17 machine-checked BB(7) RRBA proofs (shard 444) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_444_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0LD_0RB1LA_1LA1LG_1LD0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_01 : ~halts (TM_from_str "1RB1RA_1LC1RF_0RC1LD_1RE1LG_---0LB_0RA0LG_1LE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_02 : ~halts (TM_from_str "1RB0LE_0LC1LC_1LG1RD_1LA0RC_0LF---_0RF1RC_0LF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_03 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RE_1LG1LC_0LF1RC_1LB1RC_0RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_04 : ~halts (TM_from_str "1RB1LD_1LC---_1RA0RD_1LG1RE_1RF0LG_1RD0RG_1RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_05 : ~halts (TM_from_str "1RB1LE_1LC1RE_0LG1RD_---1LA_1LF0RB_1RE0LC_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RG_0LA0LE_1LF0RE_0RC0LA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_07 : ~halts (TM_from_str "1RB1RF_0LC1RE_---1LD_0LE1LF_0RF0RA_0LG0LB_1RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_08 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LE_1LE1LG_1LF1LA_0RB0RF_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_09 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RA_1LF0LE_1LD1LD_0RC0RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_10 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LD_1LC1RE_1RG0LA_0RG0LE_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_11 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_0LF1LG_---1LD_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_12 : ~halts (TM_from_str "1RB0RC_0RC0LG_0RD0LB_1LE1RD_1LC1LF_0LA0LE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_13 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0RA_0RC0LE_0LD0LF_1LG---_0LB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_14 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0RE1LA_1RF0LA_0RB0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_15 : ~halts (TM_from_str "1RB0RG_1RC1LC_0LD0RA_1LG1RE_1LF---_0LB1LB_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_444_16 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RA0LD_1RA0LE_1RC0LF_0RF1RB_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
