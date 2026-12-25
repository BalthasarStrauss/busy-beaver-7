(* RRBA7_003.v — 5 machine-checked BB(7) RRBA proofs (shard 3) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=True *)
Lemma rrba_003_00 : ~halts (TM_from_str "1RB1LE_0LC1LF_0RD1RD_0LA1RG_0LF---_1LC1LG_1LB0RC") c0.
Proof. apply (rrba72_loop1_mir _ (TM_from_str "1LB1RE_0RC1RF_0LD1LD_0RA1LG_0RF---_1RC1RG_1RB0LC") (8%nat, 16%nat) 1%nat 0%nat 2000%N). check_mirror_id7_rrba. vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_003_01 : ~halts (TM_from_str "1RB1LE_1LC1LA_---1LD_1LE0LB_1RF0LG_0RF0RA_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=True *)
Lemma rrba_003_02 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RF_0RE1RE_1LA---_1RC0LG_0RA1LF") c0.
Proof. apply (rrba72_loop1_mir _ (TM_from_str "1LB1RF_0LC0RF_1LD1LF_0LE1LE_1RA---_1LC0RG_0LA1RF") (8%nat, 16%nat) 1%nat 0%nat 2000%N). check_mirror_id7_rrba. vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=True *)
Lemma rrba_003_03 : ~halts (TM_from_str "1RB1LF_1LC1LA_---1RD_0LG0RE_1LA0RC_0LA1LE_1LE1LD") c0.
Proof. apply (rrba72_loop1_mir _ (TM_from_str "1LB1RF_1RC1RA_---1LD_0RG0LE_1RA0LC_0RA1RE_1RE1RD") (8%nat, 16%nat) 1%nat 0%nat 2000%N). check_mirror_id7_rrba. vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=True *)
Lemma rrba_003_04 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RE1LD_1LC0LA_0RF1RA_1LG0LC_0LD---") c0.
Proof. apply (rrba72_loop1_mir _ (TM_from_str "1LB1RF_1RC1LE_0LE1RD_1RC0RA_0LF1LA_1RG0RC_0RD---") (8%nat, 16%nat) 1%nat 0%nat 2000%N). check_mirror_id7_rrba. vm_cast_no_check (eq_refl true). Qed.
