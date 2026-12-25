(* RRBA7_287.v — 5 machine-checked BB(7) RRBA proofs (shard 287) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_287_00 : ~halts (TM_from_str "1RB0RD_0LC0LF_1RD0LB_1LE0RF_1LG1LA_0RD1LC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_287_01 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_0LC0LA_0RF1RG_---0RB_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_287_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA0RG_1RF0RB_1RA---_0LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_287_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RB0LC_1LA0RD_0LC0LF_1LG0LE_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_287_04 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1LG_0LE1LG_1LF0RA_0LA1LC_0RE0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
