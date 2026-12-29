(* RRBA7_3515.v — 5 machine-checked BB(7) RRBA proofs (shard 3515) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3515_00 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RG_0RA1RF_1LD---_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3515_01 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD0RB_1LB0LE_1LF0RF_0LC0LG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3515_02 : ~halts (TM_from_str "1RB0RG_1LC---_1RA0LD_1LE1RB_0RF1RA_1LD0LB_0RE1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3515_03 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE0RA_1LC0LE_0RG1LD_0RF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3515_04 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_1LB0RF_1LE0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
