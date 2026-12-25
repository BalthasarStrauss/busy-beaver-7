(* RRBA7_248.v — 11 machine-checked BB(7) RRBA proofs (shard 248) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_248_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_1LA0LD_1LF1RC_1RC0RA_1RF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_248_01 : ~halts (TM_from_str "1RB---_1LC0LE_1LE1LD_1LA0RB_0RG0LF_0RF1LB_1RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_248_02 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_0RE0LE_0RB0LD_1RB0LG_1RF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_248_03 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LB0RG_0LC1LE_0LF0RB_1LG---_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_248_04 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RA0RD_0LB1LE_0LD---_1RB0RG_0LG1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_248_05 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LE0LD_1LA0LF_---1LG_1LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_248_06 : ~halts (TM_from_str "1RB1LD_1LC1RB_---0RA_1LE1LG_0LF0LD_1RG0RG_0RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_248_07 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD1LE_1LB0RE_1RE0RA_1RG0LB_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_248_08 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LF0LD_1LA---_1LD1RB_0RG1RG_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_248_09 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD1LF_1LE0RE_0LB0RG_0LC0RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_248_10 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RA---_1RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
