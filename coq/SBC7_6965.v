(* SBC7_6965.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6965) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6965_00 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD0RF_1LE0RC_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0RD0LF_1RE0LC_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6965_01 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD0RF_1LE0RE_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0RD0LF_1RE0LE_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6965_02 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD0RF_1LE1LA_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0RD0LF_1RE1RA_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6965_03 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD0RF_1LE1LE_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0RD0LF_1RE1RE_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6965_04 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD0RF_1RC1LE_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0RD0LF_1LC1RE_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6965_05 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD1RF_1LE0RC_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0RD1LF_1RE0LC_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6965_06 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD1RF_1LE0RC_0RA0LF_1LG---_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0RD1LF_1RE0LC_0LA0RF_1RG---_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6965_07 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD1RF_1LE0RE_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0RD1LF_1RE0LE_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6965_08 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD1RF_1LE0RE_0RA0LF_1LG---_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0RD1LF_1RE0LE_0LA0RF_1RG---_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6965_09 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD1RF_1LE1LA_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0RD1LF_1RE1RA_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6965_10 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD1RF_1LE1LA_0RA0LF_1LG---_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0RD1LF_1RE1RA_0LA0RF_1RG---_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6965_11 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD1RF_1LE1LE_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0RD1LF_1RE1RE_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6965_12 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD1RF_1LE1LE_0RA0LF_1LG---_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0RD1LF_1RE1RE_0LA0RF_1RG---_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6965_13 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD1RF_1RC1LE_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0RD1LF_1LC1RE_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6965_14 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD1RF_1RC1LE_0RA0LF_1LG---_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0RD1LF_1LC1RE_0LA0RF_1RG---_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
