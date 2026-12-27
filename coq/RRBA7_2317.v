(* RRBA7_2317.v — 14 machine-checked BB(7) RRBA proofs (shard 2317) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2317_00 : ~halts (TM_from_str "1RB0RG_1LC---_1RA1RD_1LC1LE_0RC1LF_1RG0LE_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2317_01 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RA_1LB---_1LG1LF_1RG0LE_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2317_02 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD---_0LB0RA_1LF0LB_0RC1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2317_03 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RF1RD_1LA1RG_0LB1LA_1RD0LD_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2317_04 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RA0LD_1LA1LF_1RC1RB_1LD1LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2317_05 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RA1RD_1LE1RG_1RB0LF_0LB1LE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2317_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1LB1LG_0LF0LB_0LB1LE_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2317_07 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LE0LD_1LB1LG_0RB---_0LB1RG_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2317_08 : ~halts (TM_from_str "1RB1RG_1LC0LC_1LD1LB_1LE0RA_1LF0RC_1RD---_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2317_09 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD---_1RF0LE_1LF1LD_1RG0RG_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2317_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1RE---_1LF0RB_0RD1LA_1LF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2317_11 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LE0LG_0RA1LF_1RG0LE_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2317_12 : ~halts (TM_from_str "1RB0RB_1LC---_0RF1LD_1RE0LC_1RF1RD_1RA1RG_1LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2317_13 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LC0LD_1LE1LG_1LF1LA_1LA---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
