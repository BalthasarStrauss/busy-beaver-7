(* SBC7_7164.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7164) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_7164_00 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD0RF_1LE0RC_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0RD0LF_1RE0LC_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_7164_01 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD0RF_1LE1LE_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0RD0LF_1RE1RE_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_7164_02 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD0RF_1RC1LE_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0RD0LF_1LC1RE_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_7164_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD1RF_1LE0RC_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0RD1LF_1RE0LC_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_7164_04 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD1RF_1LE0RC_0RA0LF_1LG---_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0RD1LF_1RE0LC_0LA0RF_1RG---_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_7164_05 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD1RF_1LE1LE_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0RD1LF_1RE1RE_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_7164_06 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD1RF_1LE1LE_0RA0LF_1LG---_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0RD1LF_1RE1RE_0LA0RF_1RG---_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_7164_07 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD1RF_1RC1LE_0RA0LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0RD1LF_1LC1RE_0LA0RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_7164_08 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD1RF_1RC1LE_0RA0LF_1LG---_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0RD1LF_1LC1RE_0LA0RF_1RG---_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7164_09 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0RB_0LA0RE_1RG0RF_1LE1LD_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7164_10 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LC_1LC1RE_0LG1RF_0RB0LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_7164_11 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RB_0RE0RA_1LF0LE_1LC0LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_7164_12 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RB_1LC0RA_1LF0LE_1LC0LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_7164_13 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RB_1LD0RA_1LF0LE_1LC0LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7164_14 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD---_1LE1LD_0RA0LG_0RE0LE_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD---_1RE1RD_0LA0RG_0LE0RE_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
