(* SBC7_16618.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16618) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_16618_00 : ~halts (TM_from_str "1RB1RB_0LC0RF_0RA1RD_0RE0LB_1LF1RG_0LG---_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16618_01 : ~halts (TM_from_str "1RB1RB_0LC0RF_1LA1LD_1LE---_1RF0LB_1RG1LG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LF_1RA1RD_1RE---_1LF0RB_1LG1RG_1RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B D [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16618_02 : ~halts (TM_from_str "1RB1RB_0LC0RF_1LG1LD_0LE0RD_1RF0LB_1RC---_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LF_1RG1RD_0RE0LD_1LF0RB_1LC---_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16618_03 : ~halts (TM_from_str "1RB1RB_0LC0RG_1LA1LD_1LE---_0RF0LB_1LB0RF_1RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LG_1RA1RD_1RE---_0LF0RB_1RB0LF_1LF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B D [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16618_04 : ~halts (TM_from_str "1RB1RB_0LC0RG_1LA1LD_1LE---_1RF0LB_1LB0RF_1RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LG_1RA1RD_1RE---_1LF0RB_1RB0LF_1LF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B D [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16618_05 : ~halts (TM_from_str "1RB1RB_0LC0RG_1LF1RD_1LE0LD_---1LC_1RA0RE_1RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16618_06 : ~halts (TM_from_str "1RB1RB_0LC0RG_1RD0LD_0RE0LD_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16618_07 : ~halts (TM_from_str "1RB1RB_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0RA0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16618_08 : ~halts (TM_from_str "1RB1RB_0LC0RG_1RD0LD_0RE1RB_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16618_09 : ~halts (TM_from_str "1RB1RB_0LC1LB_0LD0RD_1RE0RA_1LF0RA_1LG0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1RB_0RD0LD_1LE0LA_1RF0LA_1RG0RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F C [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16618_10 : ~halts (TM_from_str "1RB1RB_0LC1LD_1RD1LA_0RF0LE_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1RD_1LD1RA_0LF0RE_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16618_11 : ~halts (TM_from_str "1RB1RB_0LC1LD_1RE1LA_0RF0LE_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1RD_1LE1RA_0LF0RE_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16618_12 : ~halts (TM_from_str "1RB1RB_0LC1LE_1RE1LD_1RC0LE_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1RE_1LE1RD_1LC0RE_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16618_13 : ~halts (TM_from_str "1RB1RB_0LC1LF_1LG1LD_0LE0RD_1RF0LB_1RC---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1RF_1RG1RD_0RE0LD_1LF0RB_1LC---_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16618_14 : ~halts (TM_from_str "1RB1RB_0LC1LF_1LG1LD_0LE0RD_1RF0LB_1RC---_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1RF_1RG1RD_0RE0LD_1LF0RB_1LC---_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
