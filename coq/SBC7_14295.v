(* SBC7_14295.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14295) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14295_00 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RG_1LE1RB_0LA1LC_0LE1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LG_1RE1LB_0RA1RC_0RE1RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_14295_01 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD1RC_0RE---_1LE1LB_0LB0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD1LC_0LE---_1RE1RB_0RB0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14295_02 : ~halts (TM_from_str "1RB0LF_1RC1LA_1LD0RD_0LB1RE_0RC0LD_0RF1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_1RD0LD_0RB1LE_0LC0RD_0LF1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C B F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14295_03 : ~halts (TM_from_str "1RB0LF_1RC1LA_1LD0RG_0LB0LE_---1RF_1LB0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_1RD0LG_0RB0RE_---1LF_1RB0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14295_04 : ~halts (TM_from_str "1RB0LF_1RC1LA_1LD0RG_0LB1LE_---1LA_1LB0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_1RD0LG_0RB1RE_---1RA_1RB0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14295_05 : ~halts (TM_from_str "1RB0LF_1RC1LA_1LD0RG_1LF0LE_---1RF_1LB0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_1RD0LG_1RF0RE_---1LF_1RB0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14295_06 : ~halts (TM_from_str "1RB0LF_1RC1LA_1LD0RG_1LF1LE_---1LA_1LB0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_1RD0LG_1RF1RE_---1RA_1RB0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_14295_07 : ~halts (TM_from_str "1RB0LF_1RC1LA_1RD0RG_0LE---_1LA1LE_1RB0LC_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_1LD0LG_0RE---_1RA1RE_1LB0RC_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14295_08 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RB_1LE1LG_1LF1LA_0LA0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RB_0LD0LB_1RE1RG_1RF1RA_0RA0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14295_09 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD1LE_0LE0LC_0LA0RE_0LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD1RE_0RE0RC_0RA0LE_0RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14295_10 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RE_0LB0RF_1RD1LD_0RG1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14295_11 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD1RE_1RE1RG_1LA0RC_1RA0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14295_12 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD---_1LE0RF_0LB1RG_0LB1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD---_1RE0LF_0RB1LG_0RB1RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14295_13 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD---_1LE0RF_0LB1RG_0LB1LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD---_1RE0LF_0RB1LG_0RB1RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14295_14 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD---_1LE0RF_0LB1RG_0LB1LG_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD---_1RE0LF_0RB1LG_0RB1RG_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
