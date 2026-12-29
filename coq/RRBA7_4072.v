(* RRBA7_4072.v — 5 machine-checked BB(7) RRBA proofs (shard 4072) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4072_00 : ~halts (TM_from_str "1RB0LC_1LA1RF_0RD1LD_1LE0LA_1LB---_1RB1LG_0LB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4072_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0RB_1LE1LC_1LB0LG_1RB1RD_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4072_02 : ~halts (TM_from_str "1RB0LD_0RC1RD_0RD0LF_1RE---_1LC0RA_1LG0RG_0LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4072_03 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RD_1LA0LG_0RB1RF_1LA---_1RG1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4072_04 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LF_0RB1RF_1LA0RG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
