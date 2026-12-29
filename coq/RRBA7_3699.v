(* RRBA7_3699.v — 5 machine-checked BB(7) RRBA proofs (shard 3699) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3699_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD1LC_0RB1LE_1RD0LC_0RA0RG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3699_01 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LC_0LF1RE_1RA1RC_0LA1RG_0RF0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3699_02 : ~halts (TM_from_str "1RB1LG_1RC0RE_0LD1LD_1LA1LC_1RF1RB_1LC1LB_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3699_03 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RB1LD_1LE1LF_0RA0RB_0LB0LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3699_04 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LC_1RE1RF_0LB1LE_0RG0RA_1RD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
