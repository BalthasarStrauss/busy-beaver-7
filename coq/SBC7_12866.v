(* SBC7_12866.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12866) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12866_00 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA1LD_0RB1RB_1RF0LC_1RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12866_01 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LB0LD_1LA0LF_0RB0LF_0RD1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RB0RD_1RA0RF_0LB0RF_0LD1RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12866_02 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LB0LD_1LA0LF_0RB1LA_0RD1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RB0RD_1RA0RF_0LB1RA_0LD1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12866_03 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LB0LD_1LA0LF_0RB1LF_0RD1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RB0RD_1RA0RF_0LB1RF_0LD1RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12866_04 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LC0LD_1LA0LF_0RB1LF_0RD0LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RC0RD_1RA0RF_0LB1RF_0LD0RG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12866_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LC0LD_1LA0LF_0RB1LF_0RD0LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RC0RD_1RA0RF_0LB1RF_0LD0RG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12866_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LF0LD_1LA0LG_0RB0LG_1LC---_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RF0RD_1RA0RG_0LB0RG_1RC---_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_12866_07 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LG0LD_1LE0LB_1LA0RF_0LD1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_0RG0RD_1RE0RB_1RA0LF_0RD1LG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [1] [0] [1;1;0] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12866_08 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RA0LD_0RE0LA_1LA0RG_1RC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12866_09 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RE0RD_0RB0LE_1LA0RG_1RC---_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12866_10 : ~halts (TM_from_str "1RB0LA_1LC1LA_1RE1LD_1RE0LG_1LB0RF_---0RC_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RA_1LE1RD_1LE0RG_1RB0LF_---0LC_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12866_11 : ~halts (TM_from_str "1RB0LA_1LC1LD_1RA0RB_0LC0RE_1RB1RF_0RD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12866_12 : ~halts (TM_from_str "1RB0LA_1LC1LE_0RA0LD_1LE---_1RF0LF_0LC0RG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RE_0LA0RD_1RE---_1LF0RF_0RC0LG_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12866_13 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LD0LD_1RE1RF_0RB1LG_0LA---_0RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12866_14 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RA0LD_0RE0LA_1LF0RG_1RF0RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
