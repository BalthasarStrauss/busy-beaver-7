(* RRBA7_414.v — 12 machine-checked BB(7) RRBA proofs (shard 414) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_414_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD0LB_1RE0LG_1LF0LF_0RB1LA_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_414_01 : ~halts (TM_from_str "1RB0RA_0RC1LE_0RD1LC_1LB1RD_1LF0LB_0LG---_0LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_414_02 : ~halts (TM_from_str "1RB0LG_0RC0RD_0RD1LE_1LC1RD_0LF1LG_0LA---_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_414_03 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LG1LD_0LE0LF_0RF---_0RB1LA_1RF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_414_04 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LD0LE_---1LE_1RF1LF_0RG0LC_0RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_414_05 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD0RA_1LE0RA_1RC0LF_1LC1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_414_06 : ~halts (TM_from_str "1RB---_1LC1LG_0RF0LD_0RD1LE_1LB0LC_0RG1RF_0LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_414_07 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_0RB0LE_0RD0LD_1RB0LG_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_414_08 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD1RB_0LB0RC_1LC1RF_1LG0RE_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_414_09 : ~halts (TM_from_str "1RB1LC_1LA1LE_1RD---_0RD1RE_1LB0RF_0LG1LD_1LG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_414_10 : ~halts (TM_from_str "1RB1LB_1RC1LG_1RD0LE_1RE1RC_0RF1LE_1LA1RD_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_414_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RA0LD_1LA1LF_1RC0LC_1LD1LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
