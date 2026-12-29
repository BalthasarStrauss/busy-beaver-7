(* RRBA7_4112.v — 5 machine-checked BB(7) RRBA proofs (shard 4112) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4112_00 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LF1LD_1RA0LC_0RA0RG_0RB1LD_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4112_01 : ~halts (TM_from_str "1RB1RA_1RC1RG_0RD0RE_1LE1RB_0LF---_0RB1LG_0LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4112_02 : ~halts (TM_from_str "1RB1RB_1LC1LE_0LF1RD_1RG1LA_---1LF_1LD0LB_1RC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4112_03 : ~halts (TM_from_str "1RB1RC_1LA1LE_0LG0RD_1LE---_0LB1LF_1RG0RA_1RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4112_04 : ~halts (TM_from_str "1RB1RD_1LC1LE_1LF0RA_0LB1LD_0LD0RG_1RG---_0LC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
