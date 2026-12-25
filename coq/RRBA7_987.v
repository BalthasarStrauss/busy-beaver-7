(* RRBA7_987.v — 5 machine-checked BB(7) RRBA proofs (shard 987) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_987_00 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LA1LA_1RE---_0RC0RD_1LG1RF_1RF0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_987_01 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LA0LD_1LC1LB_0RB0RF_1RG1RA_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_987_02 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_0LA---_1LE0RF_0RB1RG_0RA1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_987_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_0LE0LF_1LA0RG_1RB0RA_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_987_04 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LC1LD_1RE1LE_1LD1RA_1RE0LC_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
