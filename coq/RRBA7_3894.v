(* RRBA7_3894.v — 5 machine-checked BB(7) RRBA proofs (shard 3894) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3894_00 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LC1LA_0RB1RE_0RD1RF_1RG0LB_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3894_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD1LC_0RE0LB_1RA0RB_1RE1RG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3894_02 : ~halts (TM_from_str "1RB0LC_1LA1LF_0RD1LC_0RE0LB_1RA0RB_---1RG_1RE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3894_03 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1LA---_0RA1LF_0LG0LF_0RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3894_04 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1RD_0RE0LE_1RG1RF_1LA1RA_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
