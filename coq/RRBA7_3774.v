(* RRBA7_3774.v — 5 machine-checked BB(7) RRBA proofs (shard 3774) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3774_00 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RD1LC_1LG0LE_1LA---_0RG1LB_1LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3774_01 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RA0LD_1LB1LC_1LF0RB_1LG0RF_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3774_02 : ~halts (TM_from_str "1RB0LD_1LC1RF_---1LD_0LE1RG_1LA1LE_1RG0RF_0LE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3774_03 : ~halts (TM_from_str "1RB0LF_1RC1RB_0LD0RD_0RB1RE_1LA---_1LG1LA_0LD1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3774_04 : ~halts (TM_from_str "1RB0RE_1RC0RB_1RD0RF_1LA0LG_1LF1LE_0RD0RD_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
