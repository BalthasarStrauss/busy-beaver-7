(* RRBA7_1263.v — 5 machine-checked BB(7) RRBA proofs (shard 1263) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1263_00 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD0LG_1LE0LA_0RE0RF_1RA1RF_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1263_01 : ~halts (TM_from_str "1RB1LF_0LC1RE_1RA1LD_0LE0RA_0RB0LF_0LC1LG_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1263_02 : ~halts (TM_from_str "1RB1RF_1LC---_1LE0LD_1LC0LC_0RE0RA_0RG1LG_0LG1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1263_03 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RE_1RE0LD_0RF1RA_0LC1RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1263_04 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RE0LD_1RA1LG_0RF0RD_0LB---_0RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
