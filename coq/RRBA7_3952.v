(* RRBA7_3952.v — 5 machine-checked BB(7) RRBA proofs (shard 3952) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3952_00 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LA0LD_1RE1LD_0LB0LG_0RG---_1LB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3952_01 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1RF_1LC0RG_1RC0LE_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3952_02 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LD0RE_1LA0RF_0RC1RD_0RG0LD_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3952_03 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD0LA_1RD0RG_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3952_04 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0RG_1LA1LE_---0LC_0LG1RG_0RC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
