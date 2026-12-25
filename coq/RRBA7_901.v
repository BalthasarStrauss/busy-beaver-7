(* RRBA7_901.v — 5 machine-checked BB(7) RRBA proofs (shard 901) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_901_00 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RA0LD_1LE0LC_0LC1RE_0RE0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_901_01 : ~halts (TM_from_str "1RB1RG_0RC1LE_1RD0LB_1RE1LF_1LD1LA_1RA1RC_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_901_02 : ~halts (TM_from_str "1RB0LE_1LC0RA_0LD1RC_1LE1LD_0RB0RF_---1RG_0RF1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_901_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LE0RD_0RE1RC_1RA1LE_---0LD_0LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_901_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD0LB_1RE0LE_0RA1LG_0RC1RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
