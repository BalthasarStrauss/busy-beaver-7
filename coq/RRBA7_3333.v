(* RRBA7_3333.v — 5 machine-checked BB(7) RRBA proofs (shard 3333) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3333_00 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LD0LC_0LE0LA_1LF0RG_1RE---_1RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3333_01 : ~halts (TM_from_str "1RB0RD_0LC0RG_0RE0LD_0RB1RF_0LF1LA_1LC---_1RA1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3333_02 : ~halts (TM_from_str "1RB1LA_0RC1RG_1LD---_0RE0LG_1LG0RF_0RD1RA_1LF0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3333_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LF0LD_1LE1RG_0LB0LF_0LG1LA_0RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3333_04 : ~halts (TM_from_str "1RB0LA_0RC1RA_1RD0RB_1LE0LG_1RG1LF_1RD---_1RA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
