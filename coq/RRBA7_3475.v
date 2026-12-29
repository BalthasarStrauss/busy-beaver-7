(* RRBA7_3475.v — 5 machine-checked BB(7) RRBA proofs (shard 3475) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3475_00 : ~halts (TM_from_str "1RB0RE_0LC1LF_1RD1LB_1LE---_0LB1RF_0RG0RE_1RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3475_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1LA_0LA0LF_1RD1LE_1RB0LC_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3475_02 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA1LA_1RG1LB_1RF0RE_0RD1RB_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3475_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RB0LD_1LE---_0LB1LF_0LG1RA_1LE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3475_04 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD0RG_1RD1RC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
