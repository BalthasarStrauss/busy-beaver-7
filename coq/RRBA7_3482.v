(* RRBA7_3482.v — 5 machine-checked BB(7) RRBA proofs (shard 3482) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3482_00 : ~halts (TM_from_str "1RB0LF_1RC1LA_1LD0RA_1LE1LD_1RB0LG_0RB---_0LD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3482_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD1LB_0LE1LD_0RF0RA_1RE1RC_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3482_02 : ~halts (TM_from_str "1RB1RA_0LC0RF_0LF1RD_1LC1LE_1RA0LD_0RA0RG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3482_03 : ~halts (TM_from_str "1RB1RB_0LC0RF_1LA1LD_0LE---_1LB0LB_0RG1LF_0LE1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3482_04 : ~halts (TM_from_str "1RB0RC_1LA0RC_1RF0LD_1LE1RC_1RB0LE_1RD0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
