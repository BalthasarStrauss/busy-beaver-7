(* RRBA7_3858.v — 5 machine-checked BB(7) RRBA proofs (shard 3858) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3858_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LE_1RB0LC_1LF0RG_1RE1LD_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3858_01 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RB_1RF0LE_1LA1LD_0LD0RD_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3858_02 : ~halts (TM_from_str "1RB---_1LC0RB_1LF1LD_1LE0RD_1LA0RD_0LC1LG_1RE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3858_03 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1RC_0LB0RB_1RG1LF_0LG0LE_1RC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3858_04 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD0RB_1RE0LF_1LD---_0LF1RG_1LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
