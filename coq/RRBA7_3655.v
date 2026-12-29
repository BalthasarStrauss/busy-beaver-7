(* RRBA7_3655.v — 5 machine-checked BB(7) RRBA proofs (shard 3655) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3655_00 : ~halts (TM_from_str "1RB---_1RC0LB_0RD1RG_0LE1RF_1LB0RC_0RE0LB_1RE1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3655_01 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD1LG_1LE0RB_0LE1RF_1LA0LA_---1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3655_02 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RG1RD_1LC1LE_1LE0LF_1RA1LD_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3655_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LC_1LB0LG_0LF1RE_0LD0RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3655_04 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA0LB_1RE1RA_1LB0LA_1LG---_1LC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
