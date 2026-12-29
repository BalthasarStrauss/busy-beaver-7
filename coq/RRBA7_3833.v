(* RRBA7_3833.v — 5 machine-checked BB(7) RRBA proofs (shard 3833) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3833_00 : ~halts (TM_from_str "1RB0LG_0LC---_1RD1LC_1RG1RE_1LF0RD_1LG1RF_1RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3833_01 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RE1LD_1LB1LE_1LA0RE_0LA0RC_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3833_02 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LD1LA_1RE1RA_1LB1RF_0RB0RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3833_03 : ~halts (TM_from_str "1RB0RA_0RC1RE_0RD0LG_1RE0LA_1LF0RA_0LC1LB_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3833_04 : ~halts (TM_from_str "1RB1RF_1RC0LB_1RD0LB_0LE---_1RA1LE_1RG0RA_1LB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
