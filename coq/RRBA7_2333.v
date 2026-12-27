(* RRBA7_2333.v — 5 machine-checked BB(7) RRBA proofs (shard 2333) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2333_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RG0LD_0RE0LC_1RF0LA_1RA1RB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2333_01 : ~halts (TM_from_str "1RB0LG_1LC1LF_0RD0LB_0RF1RE_1RD0RD_0LA0LC_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2333_02 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LE0LD_1LB1LF_1RA1LG_1LC---_1LC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2333_03 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LA1RC_1LE1LD_1LB1LD_---1RG_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2333_04 : ~halts (TM_from_str "1RB0RA_0LB0LC_1LD1LG_1RE---_0RC1RF_1RA0RA_1LE1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
