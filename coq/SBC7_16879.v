(* SBC7_16879.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16879) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16879_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1RE1RG_0RC0RD_1LC---_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16879_01 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1RE1RG_0RC0RD_1LC---_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16879_02 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1RE1RG_0RC0RD_1LC---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16879_03 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1RE1RG_0RC0RD_1LC---_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16879_04 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1RE1RG_0RC0RD_1LC---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16879_05 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1RE1RG_1LC0RD_1LC---_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16879_06 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LD_0LE1LC_1RC1RA_0RE0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16879_07 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LD_0LE1LC_1RC1RA_0RE0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16879_08 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LD_1LB0RE_0LB---_0RA1RG_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16879_09 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA1LC_0RF0LE_0RF1LD_1LG0RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16879_10 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RE0LD_0LC0LF_1RC1LE_1RG0RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16879_11 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RE1LD_0LC1LD_0RB1LA_0RG0RC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16879_12 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RF0LD_1LE---_1RB0LG_0LG0LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_1LF0RD_1RE---_1LB0RG_0RG0RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16879_13 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RF0LD_1LE---_1RB0LG_0LG0LA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_1LF0RD_1RE---_1LB0RG_0RG0RA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16879_14 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LF1LD_1RE1RA_---0LF_1RA1LB_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;0;1;1] 15000%N. Qed.
