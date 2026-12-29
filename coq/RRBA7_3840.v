(* RRBA7_3840.v — 5 machine-checked BB(7) RRBA proofs (shard 3840) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3840_00 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD1RE_1LE---_1LA1LF_0LG0LB_1LC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3840_01 : ~halts (TM_from_str "1RB1LD_1RC1RA_1RD1RG_0LA0RE_---1RF_1LF0LC_0RB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3840_02 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LB1LD_1LA0LC_1LF1LG_1LC1RF_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3840_03 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RA0LB_0RE---_1RF1LE_1RG1RE_1RB0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3840_04 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RA_1LA---_1LE0LF_0LA1LG_0LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
