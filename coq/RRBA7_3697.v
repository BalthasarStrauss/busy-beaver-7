(* RRBA7_3697.v — 5 machine-checked BB(7) RRBA proofs (shard 3697) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3697_00 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RE_0LF0RG_0RB1RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3697_01 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RF_1LA1RG_---1RF_1RC0RA_1LD1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3697_02 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RF1LD_0LE0LC_0RF---_1LB0RB_1RA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3697_03 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1RG_0RF1LE_---1RF_0LA1LA_0RB0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3697_04 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD1LA_1LB1RE_0RC1LF_1LG0LE_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
