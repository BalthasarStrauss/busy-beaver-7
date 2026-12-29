(* RRBA7_3806.v — 5 machine-checked BB(7) RRBA proofs (shard 3806) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3806_00 : ~halts (TM_from_str "1RB0LE_0RC1RA_1RD0RA_1LB---_0RC1LF_0LG0LC_1LE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3806_01 : ~halts (TM_from_str "1RB0LE_0RC1RE_0LD1RF_1LE1RA_1RD0LA_0RG---_0RC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3806_02 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1LA_1LE0LB_0LA0LF_0LD1RE_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3806_03 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD0RA_1LE1LE_0LA0LF_1RA0RC_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3806_04 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LA_1RE0LA_1RC1RF_1RG0RB_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
