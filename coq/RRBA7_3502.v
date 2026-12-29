(* RRBA7_3502.v — 5 machine-checked BB(7) RRBA proofs (shard 3502) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3502_00 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD1LA_0LE0LC_1RG1RF_1LD---_0LB0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3502_01 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD0RA_1LE1RG_1LB0LE_1LA---_1LD1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3502_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_0LB0LG_0LF0LA_1RA1RA_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3502_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LC_0LE0RA_1LF1LC_1RA0RD_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3502_04 : ~halts (TM_from_str "1RB1RA_1RC0RB_0LD1RD_0RG0LE_1LC1LF_0LE0LB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
