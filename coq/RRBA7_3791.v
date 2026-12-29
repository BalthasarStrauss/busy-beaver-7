(* RRBA7_3791.v — 5 machine-checked BB(7) RRBA proofs (shard 3791) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3791_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1LE_1LC1LA_1LC1LF_0LG0RF_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3791_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LG_1LA1RD_1LA0LE_1RG---_0RB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3791_02 : ~halts (TM_from_str "1RB0LG_1LC---_1RD0LC_1RE1RG_0RD1RF_1LA1RF_1RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3791_03 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RD_1LE1RG_1LF0LB_1RG0RE_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3791_04 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LA0RE_1LB1RD_0RC0RF_1RG---_1RD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
