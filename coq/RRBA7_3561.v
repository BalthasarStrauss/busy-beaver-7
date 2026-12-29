(* RRBA7_3561.v — 5 machine-checked BB(7) RRBA proofs (shard 3561) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3561_00 : ~halts (TM_from_str "1RB1RB_0RC0RB_1RD0RF_1LE0LD_1RC0LD_1RG---_0RE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3561_01 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RA_1LE1LD_0RF0LF_0LD1LB_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3561_02 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LD1RA_1RE0LB_0RF0RG_0LC0LA_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3561_03 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD0RF_1LE0LC_0LF1LG_0RA1RF_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3561_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE---_0RA0RF_0RG---_1RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
