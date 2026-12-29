(* RRBA7_3539.v — 5 machine-checked BB(7) RRBA proofs (shard 3539) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3539_00 : ~halts (TM_from_str "1RB1RB_0LC0RF_1LA1LD_0LE1LG_1LB0LB_0RD1RC_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3539_01 : ~halts (TM_from_str "1RB---_1LC0LG_0LE0RD_1RA1LE_0LF0LC_1RG0LB_1RC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3539_02 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_0LA1LE_1LG1LC_0LE0RC_0RB0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3539_03 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0RG_0LB1RE_0RF0LD_1LD1RA_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3539_04 : ~halts (TM_from_str "1RB0LF_1RC---_0LD0RD_0RE1LE_0LA1LB_1LG1RF_0RC0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
