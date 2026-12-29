(* RRBA7_3810.v — 5 machine-checked BB(7) RRBA proofs (shard 3810) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3810_00 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RF_1LB0RF_0RF0LG_1LG1RC_0LC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3810_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LA0LD_0LE0RA_1LF1LC_1RD1RC_1RE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3810_02 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1RF_0RE0LF_1LB0RA_1LG1RC_1RE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3810_03 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0LA_0RE1LB_0RF0RD_1LF1LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3810_04 : ~halts (TM_from_str "1RB0LD_1LC1RF_---1LD_0LE1LE_1LA1LE_1RG0RF_0LE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
