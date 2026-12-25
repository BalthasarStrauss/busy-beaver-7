(* RRBA7_744.v — 5 machine-checked BB(7) RRBA proofs (shard 744) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_744_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LA1LE_---1LF_1RG1RF_0RC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_744_01 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE1LG_1LA1LF_1LB---_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_744_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE---_0RE0LF_1LG0RC_0LC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_744_03 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LD0RD_1RE0LA_0RF0RE_1RB0RG_---1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_744_04 : ~halts (TM_from_str "1RB0LD_0LC1LD_---1LA_1LC1RE_0RF1LE_0RG1RF_0LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
