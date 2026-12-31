(* SBC7_17411.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17411) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17411_00 : ~halts (TM_from_str "1RB0LF_1LB0RC_0LA0RD_1LE0RE_0LF1LA_1LG---_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_0RA0LD_1RE0LE_0RF1RA_1RG---_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_17411_01 : ~halts (TM_from_str "1RB0LF_1LB1LC_0LD1RG_1LE0LC_1LF0LA_0RA0RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_0RD1LG_1RE0RC_1RF0RA_0LA0LC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17411_02 : ~halts (TM_from_str "1RB0LF_1LB1LC_0LD1RG_1LE1LC_1LF0LA_0RA0RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_0RD1LG_1RE1RC_1RF0RA_0LA0LC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17411_03 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_0RA0LE_1LA0RF_0LD1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_0LA0RE_1RA0LF_0RD1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17411_04 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LA0RD_0RG1RE_1LF1RB_1LB0LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RC_0RA0LD_0LG1LE_1RF1LB_1RB0RF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17411_05 : ~halts (TM_from_str "1RB0LF_1LC0LC_1LE1RD_0RA1LB_1RC0LG_1RC---_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RC_1RE1LD_0LA1RB_1LC0RG_1LC---_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17411_06 : ~halts (TM_from_str "1RB0LF_1LC0LD_0LG0RD_0LA1RE_1LA1RB_1LB0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_0RG0LD_0RA1LE_1RA1LB_1RB0LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17411_07 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LG0RD_0LA1RE_1LA1RB_1LB0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1RG0LD_0RA1LE_1RA1LB_1RB0LD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17411_08 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RE0RD_0LA1RE_1LA1RB_1LB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1LE0LD_0RA1LE_1RA1LB_1RB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17411_09 : ~halts (TM_from_str "1RB0LF_1LC0LG_1LF0RD_1LA1RE_1LA0RC_0RD---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RG_1RF0LD_1RA1LE_1RA0LC_0LD---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17411_10 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA1LB_0LD1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD1RA_0LA1RE_0RA1RB_0RD1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17411_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_0RC1LA_1LD1RB_0LG0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE0RD_0LC1RA_1RD1LB_0RG0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17411_12 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_0RC1LA_1LD1RB_1LG0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE0RD_0LC1RA_1RD1LB_1RG0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17411_13 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LA---_0RE0RA_1LG0RA_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1RA---_0LE0LA_1RG0LA_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17411_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1LD_0RE1LA_1LE1LA_1LD1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_---1RD_0LE1RA_1RE1RA_1RD1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.
