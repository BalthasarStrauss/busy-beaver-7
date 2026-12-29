(* RRBA7_3930.v — 5 machine-checked BB(7) RRBA proofs (shard 3930) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3930_00 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0LC_0RE0RD_1RF1RE_1LG1LD_0LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3930_01 : ~halts (TM_from_str "1RB1LC_0RC1LA_0LD0LA_1RE0LG_1LF1RF_1LB0RE_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3930_02 : ~halts (TM_from_str "1RB1LC_0RC1LC_1RD0LA_1LE0RG_---1LF_1LC1LG_1LD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3930_03 : ~halts (TM_from_str "1RB1LC_1LA0LA_1LD0LB_0LE0RG_1RF---_0RG1RF_1LB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3930_04 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD0LF_1LF1RE_1RB0RD_0LE1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
