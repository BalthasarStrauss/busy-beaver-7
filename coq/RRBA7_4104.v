(* RRBA7_4104.v — 5 machine-checked BB(7) RRBA proofs (shard 4104) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4104_00 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD1LC_0RE0LF_1LE1RA_0LC0LG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4104_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RF0LD_0LE---_1LA1LG_0RG0LE_1LB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4104_02 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD1LC_0RE0LF_1RA1RA_0LC1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4104_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA1LB_1LC1RD_1RG1RA_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4104_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA1LB_1RD1RG_1LB1LE_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
