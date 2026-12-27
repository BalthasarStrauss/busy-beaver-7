(* RRBA7_2415.v — 5 machine-checked BB(7) RRBA proofs (shard 2415) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2415_00 : ~halts (TM_from_str "1RB---_1LC0LD_1LD1RD_0LE1RD_0LA1LF_1LB0RG_0RC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2415_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1RD_0RB0LC_0RG0LF_1RE0LD_0LA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2415_02 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RA_1LE1LD_0RB0LF_0LD0LG_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2415_03 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LD1LC_1RE1LD_1RF0RA_---1RE_0RG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2415_04 : ~halts (TM_from_str "1RB1RG_1RC0RD_1RD0LD_1LE0RE_1RF0LE_0LC0RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
