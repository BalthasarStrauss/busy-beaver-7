(* RRBA7_3790.v — 5 machine-checked BB(7) RRBA proofs (shard 3790) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3790_00 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RB_1LE1RD_1RD0LA_0LA0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3790_01 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_0RE0RD_0LB1RF_1RG---_1RC1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3790_02 : ~halts (TM_from_str "1RB0LA_0LC1LE_1LE1RD_0RC0RF_1LA1RE_0LA0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3790_03 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LC_1RE0LC_0LA---_1LG0RB_1LD1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3790_04 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1LA0RA_0RA1LF_0LA1LG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
