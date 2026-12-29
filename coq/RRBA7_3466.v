(* RRBA7_3466.v — 5 machine-checked BB(7) RRBA proofs (shard 3466) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3466_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE0LG_0LB1LF_1RG---_1LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3466_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_0RB1LB_1RD0RA_1RB1RG_0LC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3466_02 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RC0LD_1RE0LB_0RF---_1RG1RF_0RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3466_03 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1RF_1LE0LD_1RC0LD_1LF0RA_0RE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3466_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RD0LC_0RE1RA_0LB1RF_0RB---_1LB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
