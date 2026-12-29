(* RRBA7_3857.v — 5 machine-checked BB(7) RRBA proofs (shard 3857) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3857_00 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LA_1LE0RC_1LB1LF_1LG0LD_1RF0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3857_01 : ~halts (TM_from_str "1RB1LG_0RC0RE_0RD0RB_1LE1LB_0LE1RF_1LA0RD_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3857_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LA0LD_1LE0RC_0RF0RC_1LG0RG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3857_03 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD1RG_1LE1RE_0RA0RB_1LC---_0RE0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3857_04 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD---_1LE0LB_1RF0LD_0RF0RA_0RD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
