(* SBC7_16403.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16403) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16403_00 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LB1RD_0RE0LA_1RC0RB_0LA0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16403_01 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LB1RD_0RE0LA_1RC0RG_0LA0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16403_02 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LB1RD_1LC0RE_1RC0RB_0LA0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16403_03 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LD0RD_0LE1RB_1RB1LC_0LE0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_1RD0LD_0RE1LB_1LB1RC_0RE0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16403_04 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD0RB_1LD1LE_0LA1LB_0LE1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16403_05 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RB_1LE0LA_---1LF_1LG0LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD0LB_1RE0RA_---1RF_1RG0RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16403_06 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1LE_1LC0LG_0LA0LD_1RF0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1RE_1RC0RG_0RA0RD_1LF0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16403_07 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1LG_1LE---_1LA0RA_1LG0LC_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1RG_1RE---_1RA0LA_1RG0RC_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16403_08 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1LG_1LE0LC_1LA0RA_1LG---_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1RG_1RE0RC_1RA0LA_1RG---_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16403_09 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1RB_0LE1LF_---1RC_0LA0LG_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1LB_0RE1RF_---1LC_0RA0RG_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16403_10 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1RB_1LE1RF_---1LF_0LA0LG_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1LB_1RE1LF_---1RF_0RA0RG_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16403_11 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1RB_1LE1RF_---1LF_0LA0LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1LB_1RE1LF_---1RF_0RA0RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16403_12 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1RB_0LA0LE_1RD1LG_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1LB_0RA0RE_1LD1RG_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_16403_13 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RG_1RB0LE_---0LA_0LA0LD_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LG_1LB0RE_---0RA_0RA0RD_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1] [0] [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16403_14 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0LB_0RE0LA_1LF0RG_0LA1LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.
