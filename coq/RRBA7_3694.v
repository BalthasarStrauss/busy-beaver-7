(* RRBA7_3694.v — 5 machine-checked BB(7) RRBA proofs (shard 3694) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3694_00 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD1RD_1LE0LD_1RA0RG_1RE---_0RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3694_01 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1RG_0LE1RE_1RF0RB_1RA---_0RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3694_02 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LD---_1RA0LE_1RF1LA_1RG0RG_1RD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3694_03 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LE_0RE1LA_1LF1LA_1LA---_1LA1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3694_04 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RD_0LE---_1RB1LF_1RA0LG_1LE0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
