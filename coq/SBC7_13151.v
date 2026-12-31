(* SBC7_13151.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13151) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13151_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_1RE1RB_1RB1RE_0RG0LB_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_13151_01 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LC1LA_0RF0LA_1LC0RG_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_0RC1RA_0LF0RA_1RC0LG_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C D [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13151_02 : ~halts (TM_from_str "1RB---_1LC0RF_1LF1LD_1LE1LE_0LB0LG_1RB1LA_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RF1RD_1RE1RE_0RB0RG_1LB1RA_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13151_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LF1LD_1LE1LG_0LC1RC_1RE1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RF1RD_1RE1RG_0RC1LC_1LE1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13151_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RA0LD_1LE1LF_1RC0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LA0RD_1RE1RF_1LC0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13151_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1RD_1RF1LE_0LC0LD_0RE0LG_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13151_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE0RC_1LC0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE0LC_1RC0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13151_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LB_1LC0LG_1RB1RF_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RB_1RC0RG_1LB1LF_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13151_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LB_1LF0LG_1RB1RA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RB_1RF0RG_1LB1LA_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13151_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RB1LD_1LE1LG_0LB0LD_0LG1LA_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB1RD_1RE1RG_0RB0RD_0RG1RA_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13151_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1RA1LC_0RD0LG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13151_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0LC1RB_1RA0RA_0RG0RD_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13151_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0LC1RB_1RA1RD_1LG0RD_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13151_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0RE1RG_0LB0RA_0RE1LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13151_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC0LB_0LG0RA_0RE0RC_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
