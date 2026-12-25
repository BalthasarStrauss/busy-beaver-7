(* RRBA7_518.v — 11 machine-checked BB(7) RRBA proofs (shard 518) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_518_00 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LG0LD_1LE0RD_1RA0LF_0LB0RA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_518_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LF1LD_1RB0LG_0RB1LD_1RB---_1LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_518_02 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RB_1LA0RE_0LF0RC_0LD0LG_0RB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_518_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD0RG_1RF0LE_0LD0LD_1LA0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_518_04 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RB1LE_0LF1LC_0RB---_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_518_05 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RF_0LE0LB_1LA0LC_1LG0RC_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_518_06 : ~halts (TM_from_str "1RB1RC_1LC---_1RE1LD_0RE0LC_0RA0LF_0LG0LC_0RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_518_07 : ~halts (TM_from_str "1RB1LE_1LC0RE_---0LD_1RA0RF_1LF0LA_0RG1LC_1LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_518_08 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA1LF_0LC1LE_---0LC_0RG0RE_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_518_09 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA---_0RE1LE_1LF0LD_1RF0RB_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_518_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LD_1LE1RF_1LC1RC_0LA0LG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
