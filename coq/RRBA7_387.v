(* RRBA7_387.v — 11 machine-checked BB(7) RRBA proofs (shard 387) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_387_00 : ~halts (TM_from_str "1RB1LC_1LB1RA_0LF0LD_0LE1LC_1RF1LG_0RA0RE_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_387_01 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LB0LF_1RE---_0RF1RB_1LG0RA_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_387_02 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LC1RD_0RB0RE_1RG1LF_1LA0RF_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_387_03 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1LF_1LG1LA_1RE1RF_1LC0RF_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_387_04 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LB1RC_0LE0LF_---0RF_0LA1LA_0RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_387_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1LD_0RE1LA_1LF0RD_1LG0LC_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_387_06 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RF1LD_1RE0LC_1RF1RD_1RA1RB_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_387_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RE0LD_1LC1LF_---1LD_1LG0LC_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_387_08 : ~halts (TM_from_str "1RB0RE_1LC---_0RF0LD_0LE1LD_1LC0RC_0LA1RG_1RE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_387_09 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1LG_0RE0LF_0LB1LF_0RB---_1LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_387_10 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RF1LD_1RA0LE_0RC1LD_1LE0RA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
