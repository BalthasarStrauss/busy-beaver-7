(* RRBA7_2318.v — 5 machine-checked BB(7) RRBA proofs (shard 2318) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2318_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_0LC1LD_1LE1RB_0RD0LF_0LA1LG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2318_01 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1RA_0RC0LE_0RD0LF_0LB1LF_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2318_02 : ~halts (TM_from_str "1RB1RD_0LC1RE_0LF0LD_0RE0RG_1LB0RA_1RA0LD_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2318_03 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RG_0LE0LB_0RF1LD_0LA0RB_0RF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2318_04 : ~halts (TM_from_str "1RB1RF_0RC1LD_1RD0RA_1LE1RG_1LB0LE_---1RC_1RC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
