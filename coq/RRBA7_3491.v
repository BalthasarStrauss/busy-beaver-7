(* RRBA7_3491.v — 5 machine-checked BB(7) RRBA proofs (shard 3491) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3491_00 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_1RE0RA_1LE0LC_1LC1RD_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3491_01 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RG_1LB1RG_0LF0LA_1LB1LF_1RF0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3491_02 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD1LD_1LF1RE_---1LF_1RA0LC_1RF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3491_03 : ~halts (TM_from_str "1RB0LC_1LB0RC_0RG1RD_1LE0RA_0RC0LF_1LD---_0LD1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3491_04 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LG_1LA0RF_0LG0LD_1RG---_0RB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
