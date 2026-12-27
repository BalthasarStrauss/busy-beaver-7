(* RRBA7_3332.v — 5 machine-checked BB(7) RRBA proofs (shard 3332) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3332_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD---_1LE0LG_1LA1LD_0LB1RG_0RB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3332_01 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0RF_0RE0LD_1LF1RA_1LG---_1RE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3332_02 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RG_0RF---_1LC0RB_1RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3332_03 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LB1RC_1LE1RB_1RD0LF_0LB1LG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3332_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_1LE0LF_0LB0LC_1LE---_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
