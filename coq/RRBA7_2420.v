(* RRBA7_2420.v — 5 machine-checked BB(7) RRBA proofs (shard 2420) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2420_00 : ~halts (TM_from_str "1RB0RG_0LC0RD_0LF1LD_0LE1RA_1LB0LB_1LG1RA_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2420_01 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1LC_1LE0RC_1LF0LE_1RA1LE_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2420_02 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RG_1RE1LA_0LA0RF_0LF0RE_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2420_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1LE1LE_1LA0RG_1RA0RE_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2420_04 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA1LD_0LC1RF_0RG1RD_---0RB_1LC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
