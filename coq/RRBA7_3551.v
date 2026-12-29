(* RRBA7_3551.v — 5 machine-checked BB(7) RRBA proofs (shard 3551) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3551_00 : ~halts (TM_from_str "1RB1LB_1RC1LG_1LD0RA_1LE0LD_1RF1LD_1RA0RF_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3551_01 : ~halts (TM_from_str "1RB1RC_1LC---_1LE0RD_0LF0LE_1LD0RF_0RG1RE_1RA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3551_02 : ~halts (TM_from_str "1RB1LA_1LB0RC_0LG1LD_0LE---_1LF1RG_0RA0LC_0RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3551_03 : ~halts (TM_from_str "1RB1RA_0LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3551_04 : ~halts (TM_from_str "1RB1RA_0LC1RB_0RA1LD_1LE0LF_1LC1LC_0LG1RC_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
