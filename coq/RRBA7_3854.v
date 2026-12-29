(* RRBA7_3854.v — 5 machine-checked BB(7) RRBA proofs (shard 3854) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3854_00 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RD0LC_0RE1RA_0LB1RF_0RG---_0RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3854_01 : ~halts (TM_from_str "1RB---_0RC0RD_1LC1LA_1RB0LE_1LF1LG_1RD0LD_0LF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3854_02 : ~halts (TM_from_str "1RB---_0RC1RD_0RD0LE_1RE1LG_1LF0RA_0LC0RD_1LB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3854_03 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1RE1LA_0RF0RD_1LF1LC_1LC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3854_04 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RD1LC_1RA0LE_0RD1LE_0RG0LD_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
