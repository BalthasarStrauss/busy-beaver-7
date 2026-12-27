(* RRBA7_2970.v — 5 machine-checked BB(7) RRBA proofs (shard 2970) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2970_00 : ~halts (TM_from_str "1RB0RA_0LB0LC_1LD1LF_1RE---_1RA1RE_1LG1LB_1LG0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2970_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_0LE1LC_1LF0LC_0LG0RF_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2970_02 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_0LE0RD_0RA0LE_1RA1RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2970_03 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0RF_1LE---_0LF0LG_0RA1RD_0LF1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2970_04 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RA0LD_1LE0LD_0LF0LG_1RG---_0LA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
