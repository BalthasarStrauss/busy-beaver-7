(* RRBA7_4063.v — 5 machine-checked BB(7) RRBA proofs (shard 4063) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4063_00 : ~halts (TM_from_str "1RB1LG_1LC0RC_0RG1RD_1RF1RE_0LC---_1RG1LF_0LF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4063_01 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RC_0RA1RE_1LB1LF_1LC1LE_0LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4063_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LE_0RE0RA_1LF1LA_0RA---_1LA1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4063_03 : ~halts (TM_from_str "1RB1RA_1LC1RC_1RD0LC_0RE1LA_0LB1RF_0RG---_1LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4063_04 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LB1LD_1LE1RE_0RA0LD_1RG0LC_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
