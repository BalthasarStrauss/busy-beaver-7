(* RRBA7_4189.v — 5 machine-checked BB(7) RRBA proofs (shard 4189) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4189_00 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RD0LC_1LE1RA_0RA1LF_1LA0LG_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4189_01 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RC1RD_1LE1RF_---1LF_1RG0LF_0RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4189_02 : ~halts (TM_from_str "1RB1LC_0RC1LA_1RD0LA_1LE0RG_---1LF_1LC0LG_1LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4189_03 : ~halts (TM_from_str "1RB1LC_0RC1LE_1RD0LA_1LB0RF_1LC1LF_1LD0LG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4189_04 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LA_1LB0RD_0RG1RF_0RD1RB_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
