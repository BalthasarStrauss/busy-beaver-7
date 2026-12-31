(* SBC7_15820.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15820) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15820_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_0LA0LE_0LE1LD_0RB0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15820_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_0RE0LE_0LA1LE_0RB0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15820_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1RE_0LA1LD_0RC1RF_0LG1RB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15820_03 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LB0RE_0LC0LF_1RC1LB_0RD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_1RB0LE_0RC0RF_1LC1RB_0LD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15820_04 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LB0RE_0LC0LF_1RC1LB_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_1RB0LE_0RC0RF_1LC1RB_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15820_05 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LB0RE_0LC0LF_1RC1LB_1LB0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_1RB0LE_0RC0RF_1LC1RB_1RB0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15820_06 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LB0RE_0LC0LF_1RC1LE_0RD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_1RB0LE_0RC0RF_1LC1RE_0LD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15820_07 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LB0RE_0LC0LF_1RC1LE_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_1RB0LE_0RC0RF_1LC1RE_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15820_08 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LB0RE_0LC0LF_1RC1LE_1LB0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_1RB0LE_0RC0RF_1LC1RE_1RB0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15820_09 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LB0RE_0LC0LG_0LF1LB_0RB---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_1RB0LE_0RC0RG_0RF1RB_0LB---_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15820_10 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LB0RE_0LC0LG_0RF1LB_0LB0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_1RB0LE_0RC0RG_0LF1RB_0RB0LE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15820_11 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LB1LE_1LC0LG_---0RF_0RD1RF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_1RB1RE_1RC0RG_---0LF_0LD1LF_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15820_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0RD0RG_0RE0RG_1RF0LF_1LA---_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G D [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15820_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_0RD1RA_0RE0RG_1RF0LF_1LA---_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15820_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0LD_1LE0RE_1RG1LF_0LC0RB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0RD_1RE0LE_1LG1RF_0RC0LB_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
