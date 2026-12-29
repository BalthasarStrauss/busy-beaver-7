(* RRBA7_4129.v — 5 machine-checked BB(7) RRBA proofs (shard 4129) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4129_00 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB0RG_1LE1LE_1RA0LF_0LE0LD_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4129_01 : ~halts (TM_from_str "1RB0RB_0RC1RD_0LD1RC_1LE0RG_1LF0LD_0RC0LF_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4129_02 : ~halts (TM_from_str "1RB0RB_1LC1LG_1LD0RD_1LE1LD_1LF0LC_0LG---_0RG1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4129_03 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF0LD_1LE0LA_0RF1LG_0RD1RA_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4129_04 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LE0LD_1LC0LG_1RF1LC_1RA0RF_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
