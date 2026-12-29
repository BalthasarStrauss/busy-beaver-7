(* RRBA7_3958.v — 5 machine-checked BB(7) RRBA proofs (shard 3958) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3958_00 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD1RA_1LE---_0LF1LB_1RG1LE_0RE0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3958_01 : ~halts (TM_from_str "1RB0RD_1LB1RC_1RD0RB_1RE1LF_1LD0RF_1LA1RG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3958_02 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RD0LD_0RB0LE_1LF---_1RB1LC_1RA1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3958_03 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1LF_1LE1RA_1LG0LC_1RG1RE_1RA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3958_04 : ~halts (TM_from_str "1RB0RE_0LC1LC_1LD1LB_1RA1LG_1RF1RA_1LB1LA_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
