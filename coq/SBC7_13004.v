(* SBC7_13004.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13004) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13004_00 : ~halts (TM_from_str "1RB---_0LC0RC_1LE0RD_1LA0RG_0LF0LG_0RD1LC_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_1RE0LD_1RA0LG_0RF0RG_0LD1RC_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13004_01 : ~halts (TM_from_str "1RB---_0LC0RC_1RE1LD_0LE1LG_0RF0LB_1LG1LC_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_1LE1RD_0RE1RG_0LF0RB_1RG1RC_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13004_02 : ~halts (TM_from_str "1RB---_0LC0RC_1RF0LD_1LE0RG_1LF1LE_1RD1RB_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13004_03 : ~halts (TM_from_str "1RB---_0LC0RD_0LF1LA_0RE1LB_1LC0RC_1LG0LF_0RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0RF1RA_0LE1RB_1RC0LC_1RG0RF_0LC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13004_04 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LB_0RE1LG_1RF1LA_1LB1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD0RB_0LE1RG_1LF1RA_1RB1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13004_05 : ~halts (TM_from_str "1RB---_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13004_06 : ~halts (TM_from_str "1RB---_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13004_07 : ~halts (TM_from_str "1RB---_0LC0RD_1RD1LB_0RE1LC_0LB1RF_0RG0RA_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13004_08 : ~halts (TM_from_str "1RB---_0LC0RD_1RF0LD_0RE1RB_1LB1RG_0LF1RD_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_13004_09 : ~halts (TM_from_str "1RB---_0LC0RE_0LF1RD_1LB1RF_1RD0RD_1RA0LG_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D B [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13004_10 : ~halts (TM_from_str "1RB---_0LC0RE_0RE0LD_1LE1LA_0RF0LB_1LG1RG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0LE0RD_1RE1RA_0LF0RB_1RG1LG_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13004_11 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LB_0RE0LE_1RG1LF_1RG0LA_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RD0RB_0LE0RE_1LG1RF_1LG0RA_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13004_12 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1RD_0LD1LB_0RF0LF_1LB1RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13004_13 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1RD_0LE0RB_0RF0LE_1LB1RG_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13004_14 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1RD_1LB1RA_0RF0LD_1LB1RG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
