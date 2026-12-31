(* RRBA7_4210.v — 5 machine-checked BB(7) RRBA proofs (shard 4210) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4210_00 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD0RG_1RE1LB_0LF---_1RG1LF_0RA1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4210_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1RE0LC_0RE1LF_0RC---_0LF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4210_02 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LE0RD_0RB0RB_1LF0LA_1RC0LF_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4210_03 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD0RG_1LE1LF_1RA1RD_---0LG_0LB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4210_04 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0RF_1LE---_1RA0LF_0LB0LG_1LD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
