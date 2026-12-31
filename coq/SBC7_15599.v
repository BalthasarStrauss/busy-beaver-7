(* SBC7_15599.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15599) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15599_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA---_1LF0LE_0RA1RF_1RD1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA---_1RF0RE_0LA1LF_1LD1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15599_01 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1LF_0LE1LA_0RA---_0LB0LG_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA1RF_0RE1RA_0LA---_0RB0RG_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_15599_02 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LF_1LF0RE_0LA1RB_1RG0LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RF_1RF0LE_0RA1LB_1LG0RA_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_15599_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LG_1LF0RE_0LA1RB_1RF1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RG_1RF0LE_0RA1LB_1LF1LE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_15599_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LG_1LF0RE_0LA1RB_1RF1RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RG_1RF0LE_0RA1LB_1LF1LE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_15599_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LG_1LF1RE_0LA1RB_1RD---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RG_1RF1LE_0RA1LB_1LD---_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15599_06 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0RF_1LB0RE_1LG1RF_---0LB_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0LF_1RB0LE_1RG1LF_---0RB_1RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15599_07 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_0RC1RD_0RA0LF_1LC0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_0LC1LD_0LA0RF_1RC0RG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15599_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_0RC1RD_0RA0LF_1LC1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_0LC1LD_0LA0RF_1RC1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15599_09 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_0RC1RD_0RG0LF_1LC0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_0LC1LD_0LG0RF_1RC0RG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15599_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_0RC1RD_1LB0LF_1LC0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_0LC1LD_1RB0RF_1RC0RG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15599_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LF0LF_0RG0LC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RF0RF_0LG0RC_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15599_12 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LF0LF_1RG0LC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RF0RF_1LG0RC_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15599_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LG1LF_---0LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RG1RF_---0RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101011 d1=111111 d1a=1 *)
Lemma sbc7_15599_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LF_0RE1RE_1LE1RB_0LC0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RF_0LE1LE_1RE1LB_0RC0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C F [1] [1] [1;0;1] [1] [1;0;1;0;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;0;1;1] 15000%N. Qed.
