(* RRBA7_317.v — 5 machine-checked BB(7) RRBA proofs (shard 317) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_317_00 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RB0RF_1RE1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_317_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_1LG1RB_1LA0LC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_317_02 : ~halts (TM_from_str "1RB0LD_0RC0LF_1RD0RC_1LE0LG_0LA1LF_1LB0LE_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_317_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RF_0LE0RG_1RC0LF_1RA0LB_0RE0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_317_04 : ~halts (TM_from_str "1RB0RD_0RC1RG_1RD0LF_1RE0RA_1LF0LC_1LC0LF_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
