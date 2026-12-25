(* RRBA7_288.v — 10 machine-checked BB(7) RRBA proofs (shard 288) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_288_00 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_1LE0LD_0RA0LF_0LG0LA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_288_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LE1LD_1RB0LA_0LC1LF_1RF0RA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_288_02 : ~halts (TM_from_str "1RB0LB_0LC1LD_0RC1RD_1LE1RF_1LG1LF_1LA0RD_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_288_03 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_1RF1LB_1LF0LG_1RC0LC_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_288_04 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_---1LE_1LA0LF_1LB1LD_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_288_05 : ~halts (TM_from_str "1RB0RC_1RC0LG_1RD1RA_1LE1LF_1RC1LD_---0LG_0LC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_288_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE0LD_1LB1LE_1LF0LC_1LG---_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_288_07 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LB1RC_0LE0RF_---0RB_0LA1LG_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_288_08 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LC_0RD0RA_1RG0RF_---1RA_0LB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_288_09 : ~halts (TM_from_str "1RB0LG_1LC1RB_0RE1LD_1LA1LE_0LF0LC_1RG0RC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
