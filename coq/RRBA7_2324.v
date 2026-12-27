(* RRBA7_2324.v — 5 machine-checked BB(7) RRBA proofs (shard 2324) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2324_00 : ~halts (TM_from_str "1RB0LA_0RC1LD_0LD1RE_1LA1RF_0RB0RG_1LA1RG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2324_01 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB---_0RA1LE_1LD0LG_1RE1RA_1LD1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2324_02 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_1LC1LG_1RA0LD_0RC0RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2324_03 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE0LD_1LC0LF_---0RA_0RA1RD_0LE1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2324_04 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_0RE0LF_1RA0RG_1RE0LC_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
