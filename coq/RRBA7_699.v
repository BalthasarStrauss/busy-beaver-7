(* RRBA7_699.v — 5 machine-checked BB(7) RRBA proofs (shard 699) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_699_00 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RB1LC_1RA0LE_1LG1LA_1LE0RC_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_699_01 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RB0LD_1LE1RE_0LC0RE_1RA1RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_699_02 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RE1RD_1LF1LE_0RA1RC_0LC0LF_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_699_03 : ~halts (TM_from_str "1RB1LF_1LC0LD_1RA0RD_0LA1RE_1LD0RE_0LB1LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_699_04 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LF1LA_0RE0RD_1LF0LC_1LB1LG_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
