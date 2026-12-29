(* RRBA7_3882.v — 5 machine-checked BB(7) RRBA proofs (shard 3882) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3882_00 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD1RG_1LF1LE_0LA1LD_0RG0LD_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3882_01 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1LA0LE_0RA1LF_0LA1LG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3882_02 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE1LG_1RE1LF_0LA0RF_1RE0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3882_03 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD0LA_1RE---_0LG1RF_1LG0RB_0RA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3882_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RD1LB_0LG0RA_1LF---_1LD1LA_0RA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
