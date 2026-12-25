(* RRBA7_232.v — 17 machine-checked BB(7) RRBA proofs (shard 232) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_232_00 : ~halts (TM_from_str "1RB---_0RC1LG_0RD0RC_0RE1RA_1LE0LF_1LC0LF_1LE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_01 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RF0LD_1LE0RA_0RF1LB_1LC1RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RF1LA_1RB1LE_0LC1RB_0RC0RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_03 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RD1LA_0RF1RA_1LF0LC_0LA0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_1LE1LG_0LC0LE_0RG---_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_05 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LE1RC_0LA1LF_1LG1LB_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_06 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA0LC_0RB1RE_1LC0RG_0RD---_0LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_07 : ~halts (TM_from_str "1RB---_1LC0RB_0RE0LD_0RB1LE_0RF0LF_1RG0LC_1RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_08 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RB_1LB---_0LF0LB_0RG1LG_1LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_09 : ~halts (TM_from_str "1RB1LB_0LC1RD_0LA0LD_1LA1LE_---1RF_1RG0RF_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_10 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_0RB1RE_0LF0RC_0RG1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LE_0LC0LG_0LC0RE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_12 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1LD_0LC1LG_0RF0RE_1RB1RF_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_13 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RB_0RC0LE_0RD1LF_0LA0LB_1RE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_14 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA1RA_1LF0RE_0RB1RE_0LG0LC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_15 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RF1LD_1RE0LC_0RG1RD_1RA---_1LE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_232_16 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LC0LD_1LA---_1LF0RB_1LG1LE_1LD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
