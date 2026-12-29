(* RRBA7_3762.v — 5 machine-checked BB(7) RRBA proofs (shard 3762) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3762_00 : ~halts (TM_from_str "1RB1RG_0RC1RA_0LD1RF_1LE0RB_1RB0LE_0RD1RF_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3762_01 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD1LC_1RE1RD_1LF0RC_---1LG_1LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3762_02 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD0RG_1LE0LF_1RA0LF_1LD1LD_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3762_03 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RE0LD_1LB1LD_0RA1RG_0RC1RE_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3762_04 : ~halts (TM_from_str "1RB---_1LC0RB_1LF1LD_1LE0RD_1LA1RC_0LC1RG_1RD1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
