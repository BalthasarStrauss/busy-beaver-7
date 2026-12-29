(* RRBA7_3705.v — 5 machine-checked BB(7) RRBA proofs (shard 3705) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3705_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1RC0LF_0LB1RA_1LE1RB_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3705_01 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE0LG_1LA1LF_1LD1LA_0LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3705_02 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RF_0RC0LE_1LD1LC_1RB0RA_0RB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3705_03 : ~halts (TM_from_str "1RB---_1RC1LD_1RD1LF_1LE1RG_0LG0LC_0LG1RE_1RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3705_04 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD0RB_0LD1RE_1LA0RF_0RG0LG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
