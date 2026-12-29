(* RRBA7_3542.v — 5 machine-checked BB(7) RRBA proofs (shard 3542) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3542_00 : ~halts (TM_from_str "1RB0RD_0RC1RC_1LA0RC_0LD1LE_1RA0LF_1LG1LF_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3542_01 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RE1LD_0LB1LG_1LB1RA_1RE1RA_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3542_02 : ~halts (TM_from_str "1RB0RG_0RC0RG_0LD0RA_1LE---_1LF0LB_1LA1LC_1LE0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3542_03 : ~halts (TM_from_str "1RB1LC_0RC0RG_1RD0LE_1RE0RA_1RF0LE_0LA---_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3542_04 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD1LF_1LA1LG_1RF---_1RB0LC_1RF0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
