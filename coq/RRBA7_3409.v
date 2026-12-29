(* RRBA7_3409.v — 5 machine-checked BB(7) RRBA proofs (shard 3409) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3409_00 : ~halts (TM_from_str "1RB0RE_0LC---_0LE1LD_1LE1LF_0RF1RD_1RG0RG_1RA1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3409_01 : ~halts (TM_from_str "1RB0RE_0RC1LD_0LD---_1RE1RG_0RF1LG_1LA1RG_0RA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3409_02 : ~halts (TM_from_str "1RB0RF_0LC---_1RE1LD_1LB0LA_1RA0LD_1LB0RG_1LB0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3409_03 : ~halts (TM_from_str "1RB0RF_0LC0RF_0LE1LD_1LE0LG_1RA0LB_1LD1RA_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3409_04 : ~halts (TM_from_str "1RB0RF_0LC0RG_---1LD_1LE1LD_1RF0LD_0RB1LA_1RA1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
