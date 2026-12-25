(* RRBA7_898.v — 5 machine-checked BB(7) RRBA proofs (shard 898) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_898_00 : ~halts (TM_from_str "1RB1RA_0LC0LG_---1LD_1RE0LF_0RA1LE_1LC0RG_0LD0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_898_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RB1LD_0LE---_1RF1LE_1RA0RC_0RG0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_898_02 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RD1LC_1LA1RE_1RD0RD_1RA1RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_898_03 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LE1LD_0LC0LC_1LF0LG_1RA1LC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_898_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LF_1LA0RA_1RB0RG_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
