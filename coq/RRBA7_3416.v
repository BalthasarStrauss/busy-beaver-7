(* RRBA7_3416.v — 5 machine-checked BB(7) RRBA proofs (shard 3416) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3416_00 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RF_0RD0RD_0RG---_0LD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3416_01 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0RG_1LC---_0LB0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3416_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA1LE_0LC0RF_0LB0LA_0RG---_1LA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3416_03 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_0LE0RG_0RB0LF_0LD---_0RG1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3416_04 : ~halts (TM_from_str "1RB0LC_1RC0RB_1RD1RF_1LE1RC_1LA0LE_1LE0RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
