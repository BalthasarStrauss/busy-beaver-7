(* RRBA7_3437.v — 5 machine-checked BB(7) RRBA proofs (shard 3437) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3437_00 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD0LE_0LB1RF_---1LD_1RA1LG_0LA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3437_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1RA1LF_0LC1LA_0LF0LG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3437_02 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LD1LA_0RD0RE_0LA0RB_1LG0RA_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3437_03 : ~halts (TM_from_str "1RB1LD_1RC0LD_0LA1RF_0LD0LE_1RB1LA_1LC1RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3437_04 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_0RE0RG_0LB1RF_0RD0LC_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
