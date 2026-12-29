(* RRBA7_3692.v — 5 machine-checked BB(7) RRBA proofs (shard 3692) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3692_00 : ~halts (TM_from_str "1RB1RA_1RC1RG_0RD0RE_1LE0RB_0LF---_0RB1LG_0LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3692_01 : ~halts (TM_from_str "1RB1RE_1RC1RA_0RD0RC_1LE1LB_0LF1RG_1LA0LD_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3692_02 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1RB_1RF1LE_1LF0LG_0RG1RB_0LA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3692_03 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1LF_1LE1RG_0RC0LC_0LG1RE_1RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3692_04 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1LE0LD_0RB0LC_1RE1RA_0LF0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
