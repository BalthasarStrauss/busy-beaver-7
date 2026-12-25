(* RRBA7_477.v — 10 machine-checked BB(7) RRBA proofs (shard 477) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_477_00 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_1LF1LC_0LA---_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_477_01 : ~halts (TM_from_str "1RB0RE_1LC0RB_1LG1LD_1RA0RF_0LD0LA_---1RB_0LC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_477_02 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LE0LF_---0LA_0LA1LG_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_477_03 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RA0LD_0RD1RE_1LA0RF_1LG0LC_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_477_04 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE1RD_1LB0RD_1LD0LF_1RG1RA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_477_05 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD0LG_1LD0RE_---0RA_1LG1LC_1LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_477_06 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1LD_1LE0LA_1LF---_1LG0RG_1RB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_477_07 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1RE_0LA1RG_1RC0LF_0RA1RD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_477_08 : ~halts (TM_from_str "1RB---_1LC1RD_0RF1LD_1RE0LC_1RG1RD_1RF0RE_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_477_09 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LE0RD_0LG0RB_1LF---_0RA1LD_0LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
