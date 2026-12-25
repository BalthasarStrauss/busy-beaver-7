(* RRBA7_709.v — 11 machine-checked BB(7) RRBA proofs (shard 709) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_709_00 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LG1LA_0LA1RE_0LF1RB_1RF1LD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_709_01 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA0LD_1RE1LC_1LB1LD_1LD1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_709_02 : ~halts (TM_from_str "1RB1RD_0LC1RG_0RF1LD_1RA0LE_0RB1RB_1RF0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_709_03 : ~halts (TM_from_str "1RB1RF_1LC---_1RG1LD_0RE1LG_0RF1RE_1LG1RG_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_709_04 : ~halts (TM_from_str "1RB1LC_1RC1RA_0RD1RF_0LE1RG_0LC1LA_1LE0LE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_709_05 : ~halts (TM_from_str "1RB1RE_0RC1RF_0LD1RG_1LD1LE_1RA1LB_1LD0LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_709_06 : ~halts (TM_from_str "1RB0RG_1LB0LC_1LD0LF_1LE0RA_1LF1LC_1RD---_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_709_07 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RA_0RB1LE_1RF0LD_1RA0LA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_709_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE1LF_1LC---_0LG0LB_0LB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_709_09 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD1RA_1LE1LF_1RC0LD_0RA0RE_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_709_10 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA0LD_1LE---_1LF0RB_1LG1LE_1LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
