(* RRBA7_3559.v — 5 machine-checked BB(7) RRBA proofs (shard 3559) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3559_00 : ~halts (TM_from_str "1RB1RB_0RC0RG_1LC0LD_1LE0RA_1LF0LE_1RD0LE_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3559_01 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LA_0RE1RF_0LB1RF_0RG---_0RD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3559_02 : ~halts (TM_from_str "1RB0LD_0RC1LA_1RD1RF_0LE1LA_0RA1LC_0RG---_1RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3559_03 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RD1RC_1LE0RF_1LB0LE_1LE0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3559_04 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD0RG_0LE1LD_1LA1LE_0RB1LC_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
