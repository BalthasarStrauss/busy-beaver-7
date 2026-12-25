(* RRBA7_613.v — 12 machine-checked BB(7) RRBA proofs (shard 613) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_613_00 : ~halts (TM_from_str "1RB0LF_0LC---_1RD0RD_1RE0RB_1LF1RC_1LG0LA_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_613_01 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RE_0LF0LC_0RF0RA_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_613_02 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_1RG0RF_0LG0LA_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_613_03 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_0LD0LB_1LG1LD_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_613_04 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LD1RD_1RA0LE_0LA1LF_0RB1LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_613_05 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1LD_1LE0LG_0RF1LA_1LC1RF_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_613_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RG0LD_1LE1LG_1LF---_1LA0RA_0LD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_613_07 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LA1LA_1RF---_1LB0RF_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_613_08 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD0RA_1LE1LB_1LB1LG_0LE0RD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_613_09 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LF1LA_---1RE_1LC0RE_1LB1RA_1RE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_613_10 : ~halts (TM_from_str "1RB---_0RC1RG_0LD1RG_1LD0LE_1LF1LG_1RE1LA_1LE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_613_11 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD0RB_1LE0LC_0RG0LA_1LD1RE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
