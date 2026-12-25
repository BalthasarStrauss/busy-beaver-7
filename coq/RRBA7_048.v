(* RRBA7_048.v — 5 machine-checked BB(7) RRBA proofs (shard 48) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_048_00 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1LE0RB_1LF1RG_1RE---_1RD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_048_01 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1RE0LF_0RE0RA_0LD1LG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_048_02 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RB1LD_0LE1LA_0LF---_0RG0RB_0RG1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_048_03 : ~halts (TM_from_str "1RB0LC_1LC1RC_1LD0RB_1RC1LE_1LF---_0RB1LG_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_048_04 : ~halts (TM_from_str "1RB0LC_1LC1RD_---0LD_0LE0LG_0LF1RF_1RA0RB_1LA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
