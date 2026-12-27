(* RRBA7_3345.v — 5 machine-checked BB(7) RRBA proofs (shard 3345) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3345_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RF_0LE---_0RG0LF_1RE0LB_0LA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3345_01 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RB_1RE0LG_1LF1RD_1RC0LF_1RB1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3345_02 : ~halts (TM_from_str "1RB---_1LC0RD_0RG1LA_0RE1LE_0LF0RA_1RC1LG_1RE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3345_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LG_1LF0RA_1RB0RG_1RB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3345_04 : ~halts (TM_from_str "1RB---_1LC1LF_1RA0LD_1LE0LE_1LF0LD_0RF0RG_1RC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
