(* RRBA7_3527.v — 5 machine-checked BB(7) RRBA proofs (shard 3527) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3527_00 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RB0LD_1LE1RE_0LC0RE_1RA1RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3527_01 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LB_1LE1RC_0LA---_0LG0RB_1LD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3527_02 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD0RA_0LE1LB_1LF1LE_0LG0LD_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3527_03 : ~halts (TM_from_str "1RB1RG_0LC---_0RA0RD_0RE1RD_0LF1RC_1LG0LG_1RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3527_04 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RF_1LB1LE_0LG1LB_0LF0RG_1RC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
