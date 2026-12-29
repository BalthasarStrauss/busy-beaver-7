(* RRBA7_3959.v — 5 machine-checked BB(7) RRBA proofs (shard 3959) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3959_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LB_1RE0LG_---1RF_0RG0RA_0LB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3959_01 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD1LC_0RE0LF_0RF1RA_0LC1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3959_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA1LB_1RD0LC_1RG1RA_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3959_03 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LC_1RE1LD_1RB1RF_1LE1RA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3959_04 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LD0LC_0LE0RA_1RF1LB_1RA1RC_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
