(* RRBA7_3906.v — 5 machine-checked BB(7) RRBA proofs (shard 3906) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3906_00 : ~halts (TM_from_str "1RB---_0RC0LG_1LB1RD_1RE0RF_1LF1LC_1LG1LB_0LD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3906_01 : ~halts (TM_from_str "1RB---_0RC1LC_1RD0LG_1LB1LE_1LG1RF_1RD0RE_0LF0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3906_02 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0LB_0RE1LB_0RF1RC_0RA0RG_1RE0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3906_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LB1LG_1RF1RF_0RG1RA_0LB1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3906_04 : ~halts (TM_from_str "1RB---_1LC1RC_1RD0LC_0RE1LE_0LB1RF_0RG1RA_1LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
