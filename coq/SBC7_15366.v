(* SBC7_15366.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15366) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15366_00 : ~halts (TM_from_str "1RB1LB_1LC1RG_1LD0RD_0LF1LE_0RC---_1RE1LA_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LG_1RD0LD_0RF1RE_0LC---_1LE1RA_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15366_01 : ~halts (TM_from_str "1RB1LB_1RC---_1LC0LD_0LG1LE_1RE0RF_0RD1LD_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_1RC0RD_0RG1RE_1LE0LF_0LD1RD_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15366_02 : ~halts (TM_from_str "1RB1LB_1RC---_1LC0LD_0LG1LE_1RE0RF_0RD1LD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_1RC0RD_0RG1RE_1LE0LF_0LD1RD_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15366_03 : ~halts (TM_from_str "1RB1LB_1RC---_1LC0LD_0LG1LE_1RF0LF_0RD1RD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_1RC0RD_0RG1RE_1LF0RF_0LD1LD_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15366_04 : ~halts (TM_from_str "1RB1LB_1RC---_1LC0LD_0LG1LE_1RF0LG_0RD1RD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_1RC0RD_0RG1RE_1LF0RG_0LD1LD_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_15366_05 : ~halts (TM_from_str "1RB1LB_1RC---_1LC0RD_1RF1LE_0LD0LG_1RC0RE_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D F [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15366_06 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RF_1RG1LE_0RF0RA_0RG0LC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15366_07 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RF_1RG1LE_0RF0RA_0RG0LC_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15366_08 : ~halts (TM_from_str "1RB1LB_1RC---_1RD0LE_1LE0RG_0RC0LF_0LA1RD_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15366_09 : ~halts (TM_from_str "1RB1LB_1RC---_1RD0LE_1LE0RG_0RC0LF_0LA1RD_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15366_10 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LE_1LB1RF_---0LB_0RG0LA_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15366_11 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LF_1LE1RE_0RG0LA_---0LE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15366_12 : ~halts (TM_from_str "1RB1LB_1RC0LB_1RD0RF_1LE1LE_0RC0LA_1RG---_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15366_13 : ~halts (TM_from_str "1RB1LB_1RC0LC_0RD1RE_1LE1RF_0LB0RG_0RE1LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_15366_14 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD0RG_1LG1LE_0RB0LF_0RC---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RC_1RD0LG_1RG1RE_0LB0RF_0LC---_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
