(* SBC7_13130.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13130) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13130_00 : ~halts (TM_from_str "1RB---_0RC---_1LD1LE_0LE1RF_0RF1LC_0LA0LG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC---_1RD1RE_0RE1LF_0LF1RC_0RA0RG_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13130_01 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_0LE0RF_0RG1RF_1LD0LC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13130_02 : ~halts (TM_from_str "1RB---_0RC---_1LD1RF_1RE0LF_0RC1LD_0RG0LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13130_03 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RG_0LE0LB_0LF0RD_1RA1LC_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD0LG_0RE0RB_0RF0LD_1LA1RC_0RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B C [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13130_04 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0LD_1RE0LG_1RF1LC_0RG0RA_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13130_05 : ~halts (TM_from_str "1RB---_0RC0LC_0LD1LF_0LE0RB_1RF1LA_1RG0LD_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_0RD1RF_0RE0LB_1LF1RA_1LG0RD_1RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13130_06 : ~halts (TM_from_str "1RB---_0RC0LC_0RD0LE_1LE1LF_0LF0LA_1LG0RA_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_0LD0RE_1RE1RF_0RF0RA_1RG0LA_0LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13130_07 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LG_1RE0RD_1RA1RF_1LG0RB_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13130_08 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RD_0LE1RG_1RA1LF_0LE0RB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13130_09 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_1LE0RB_0RF0RB_0LB0LA_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13130_10 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_1LE1LF_0RF0RB_0RE0LA_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13130_11 : ~halts (TM_from_str "1RB---_0RC0LD_0LD0RE_1RE1LG_1RF0RA_1LB0LE_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13130_12 : ~halts (TM_from_str "1RB---_0RC0LD_0LD0RG_1RE0LE_1RF0LE_1LB0LG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13130_13 : ~halts (TM_from_str "1RB---_0RC0LD_0RD1RC_0LE0LA_1RF0LG_1LE0RC_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0LD1LC_0RE0RA_1LF0RG_1RE0LC_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13130_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0LG_0LE1RC_1RB1LF_0LB1LA_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0RG_0RE1LC_1LB1RF_0RB1RA_0LE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
