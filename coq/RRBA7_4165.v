(* RRBA7_4165.v — 5 machine-checked BB(7) RRBA proofs (shard 4165) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4165_00 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LA1RD_0RG0RE_1RF---_0LA1LA_1RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4165_01 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LA0RG_1RE0RB_1RC0LA_1RC0LB_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4165_02 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LA0LD_0RE0RB_1RD---_0LA1LE_1RB0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4165_03 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD1LA_0RD0LE_1LA1LD_0RC1LG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4165_04 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LA0LB_0RE1RF_1RF1RE_0LG0LE_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
