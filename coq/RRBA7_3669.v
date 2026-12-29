(* RRBA7_3669.v — 5 machine-checked BB(7) RRBA proofs (shard 3669) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3669_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD0RE_1LA0RB_1LF1RF_1RG---_1RD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3669_01 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD0RG_1RD0RF_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3669_02 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD1RG_0RE0RD_0LB1RF_0RD0RC_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3669_03 : ~halts (TM_from_str "1RB---_1LC0RB_1LF1LD_1LE0RD_1LA0RD_0LC1LG_1RD1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3669_04 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LD1LB_1RE0LC_---0RA_0LG0RA_1RB1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
