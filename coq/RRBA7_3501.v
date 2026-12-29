(* RRBA7_3501.v — 5 machine-checked BB(7) RRBA proofs (shard 3501) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3501_00 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA1LD_1RE0LG_---1RF_0RA0RC_1LC1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3501_01 : ~halts (TM_from_str "1RB---_0RC0RC_1LD1RC_0LE0RF_1RB1LF_0LG1LA_1LC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3501_02 : ~halts (TM_from_str "1RB---_1RC1RB_0RD0LD_1LE0RF_0LB0LG_1LD0RG_1RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3501_03 : ~halts (TM_from_str "1RB0LF_0RC1LC_0LD0RG_1LE---_0LA0RF_1RB1LD_0LA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3501_04 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RG1LD_1LA1RE_---0RF_1RC0LD_0LB1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
