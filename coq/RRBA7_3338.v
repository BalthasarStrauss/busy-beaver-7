(* RRBA7_3338.v — 5 machine-checked BB(7) RRBA proofs (shard 3338) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3338_00 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LG_1RE0RA_1LF0LC_0RD0LC_1LC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3338_01 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RG_1LE0LE_0LE1LF_1LB0RB_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3338_02 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RF_0LE0RA_1RC0LF_1RG0LB_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3338_03 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LA_0RE1LG_0LF1LA_1LD---_1RA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3338_04 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LA_1LE1LG_0RC1LF_1RA---_1RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
