(* RRBA7_3979.v — 5 machine-checked BB(7) RRBA proofs (shard 3979) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3979_00 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD0RA_1LE1RD_1RC0LF_0RC1LG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3979_01 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LG1RD_---0RE_1RF0RG_1LA---_1RA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3979_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LG1LE_1LB0LA_---1RB_1LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3979_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA1RG_0LB1LD_0LA1LD_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3979_04 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD1RF_0LA0LG_1LD1LA_1RE0RF_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
