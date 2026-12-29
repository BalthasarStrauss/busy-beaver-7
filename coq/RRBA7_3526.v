(* RRBA7_3526.v — 5 machine-checked BB(7) RRBA proofs (shard 3526) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3526_00 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LE0RD_0LC0RA_0LA0LC_1LB0RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3526_01 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_1LC1RG_0RD0RA_0RE1RD_1RF0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3526_02 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0RE_1LE0LG_0RA0LF_1RC0LE_1RE1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3526_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE---_0RA1RF_1LG0RB_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3526_04 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LF0LD_0LE---_1LA0LB_1LE0RG_1RF0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
