(* RRBA7_093.v — 5 machine-checked BB(7) RRBA proofs (shard 93) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_093_00 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LD0LC_1LE0RD_0RB1RC_1RA1RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_093_01 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RA1RD_1LA0LE_0RC0RB_0LB1LA_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_093_02 : ~halts (TM_from_str "1RB0LF_1RC0LA_0LD1RA_0RE1LD_1LG1LA_1LE0RD_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_093_03 : ~halts (TM_from_str "1RB0LF_1RC0LA_0LD1RA_1LE1LD_1LA1LG_1RA0RC_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_093_04 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RG_0RE0LE_0RA0LD_1RA1LB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
