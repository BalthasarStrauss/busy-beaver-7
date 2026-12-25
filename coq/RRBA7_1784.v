(* RRBA7_1784.v — 5 machine-checked BB(7) RRBA proofs (shard 1784) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1784_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_0LE0LG_1LF0RG_1RB1LA_1RB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1784_01 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD---_0LE1LD_1RF0LA_0RA0RF_0RA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1784_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0RA0LE_0LF---_1RD0LG_1RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1784_03 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RE0LD_1RC1LE_1LF---_1LA1RF_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1784_04 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RD_0LE1RF_0RA0LC_0RA0RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
