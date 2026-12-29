(* RRBA7_3536.v — 5 machine-checked BB(7) RRBA proofs (shard 3536) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3536_00 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD1LA_0LE0LB_0RG1RF_1LG---_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3536_01 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RA0LD_0LB0LD_1RF---_1RG0RC_0RF0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3536_02 : ~halts (TM_from_str "1RB1RF_0RC0LD_1RD0RA_1LE1RG_1LB0LE_1LD---_0LA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3536_03 : ~halts (TM_from_str "1RB0LA_0RC0RB_0LD1RF_1LE1RE_1RD0LA_0RB1RG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3536_04 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RG0LD_1LE---_1LF0RC_1LA1RB_0RB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
