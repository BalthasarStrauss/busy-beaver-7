(* RRBA7_3939.v — 5 machine-checked BB(7) RRBA proofs (shard 3939) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3939_00 : ~halts (TM_from_str "1RB0LC_1LC---_1RD1LC_0LC0RE_1RF1LD_1RA0RG_0RD0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3939_01 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RF_0LE1LB_1RE1LF_0LA0RF_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3939_02 : ~halts (TM_from_str "1RB0LD_1RC0LA_0LA1RF_1LG1RE_1LB0RD_1RE1RA_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3939_03 : ~halts (TM_from_str "1RB0LD_1RC0LC_0RD0RG_1LE1RF_0LA0RB_1RD---_0RA1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3939_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LD0RE_1RC0LE_0RG1RF_1LA---_1LF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
