(* RRBA7_557.v — 11 machine-checked BB(7) RRBA proofs (shard 557) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_557_00 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD1RA_1RE1LF_0LF1RF_0RG1LA_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_557_01 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RG1LA_0LG1LE_0LF1LC_0RB---_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_557_02 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LB---_0LE0LB_1LD0LF_0LG1RG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_557_03 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LA1LD_1LE1LF_1RF0LD_0LD0RB_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_557_04 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD0LE_1LE0LB_1RA0LF_0RF1LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_557_05 : ~halts (TM_from_str "1RB1LB_0RC1RG_0LD0RA_1LE0LA_---0LF_1LA1LD_1RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_557_06 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD1RG_0RE1RE_1LE0LA_0RF1RE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_557_07 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0LB_1LE0RG_0RF0LF_0RA0LE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_557_08 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0LF_1RE1RB_1LF---_0RA0LB_0RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_557_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RB1LD_1LA0LC_1RG0RA_1RA1RA_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_557_10 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RE1LD_1RE0LG_0LG1RF_1LB0RE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
