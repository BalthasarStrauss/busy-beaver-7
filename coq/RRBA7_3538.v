(* RRBA7_3538.v — 5 machine-checked BB(7) RRBA proofs (shard 3538) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3538_00 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LA_1RE1LF_1LE0RF_1RA0LG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3538_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LC_0LE1LC_0RA---_1RA1RG_1RF0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3538_02 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_0RE1RG_0LB1LF_0RD0LG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3538_03 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LA1RA_---1LE_0RF1LA_0RC1RF_0RD1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3538_04 : ~halts (TM_from_str "1RB0RG_0LC1LA_0RD1LC_---0LE_1LF1RG_1RD0LB_1RA1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
