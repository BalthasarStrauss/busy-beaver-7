(* RRBA7_692.v — 5 machine-checked BB(7) RRBA proofs (shard 692) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_692_00 : ~halts (TM_from_str "1RB---_0LC1LB_0LF1LD_0LE0RB_1LF0RG_1LG0LA_1RE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_692_01 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD0LC_0LE1LG_1LF0RA_1RB---_0LC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_692_02 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RD0LB_1LE1RE_1RA1LB_0LE0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_692_03 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA1RD_1RB0LE_1LF0RG_0LG1LD_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_692_04 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RA_1RE0LA_1LF0RC_1LD0LG_---1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
