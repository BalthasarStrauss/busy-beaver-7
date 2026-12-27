(* RRBA7_2944.v — 5 machine-checked BB(7) RRBA proofs (shard 2944) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2944_00 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD1RG_1LE0RB_0LA1RC_0LE0RD_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2944_01 : ~halts (TM_from_str "1RB0LG_1LC---_1RD0LC_0RE1RG_1LB1RF_0RE0RF_1RA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2944_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LA1LE_---1LF_1LG1RF_0RC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2944_03 : ~halts (TM_from_str "1RB0RD_1RC0RF_0LD1RA_1LF0RE_0RC---_0LG1LC_0RE1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2944_04 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LD0RA_1LF1LE_0LD---_1RF1LB_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
