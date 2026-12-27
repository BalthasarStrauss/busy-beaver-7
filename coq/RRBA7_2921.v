(* RRBA7_2921.v — 5 machine-checked BB(7) RRBA proofs (shard 2921) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2921_00 : ~halts (TM_from_str "1RB1LD_0RC1RD_1RD1RE_0LA1LD_0RF0RG_0LG0RB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2921_01 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG0RD_0LA1RE_1LD0RE_0LB---_1LE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2921_02 : ~halts (TM_from_str "1RB0LA_0RC1LB_1LA0RD_0RC1LE_1LF1RG_1RE---_1RC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2921_03 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD0LA_1RE1LB_0LB0RF_0RC0LE_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2921_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE1LG_1LC0LG_0RE0RB_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
