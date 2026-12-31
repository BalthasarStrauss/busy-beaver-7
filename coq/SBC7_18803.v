(* SBC7_18803.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18803) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18803_00 : ~halts (TM_from_str "1RB0RA_0LC---_0LF0RD_0RE0LA_1LC1RF_1RD0LG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18803_01 : ~halts (TM_from_str "1RB0RA_0LC---_0LF0RD_0RE0LD_1LC1RF_1RG0LD_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18803_02 : ~halts (TM_from_str "1RB0RA_0LC---_0LF0RD_0RE0LE_1LC1RF_1RG1LC_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18803_03 : ~halts (TM_from_str "1RB0RA_0LC---_0LF0RD_0RE0LG_1LC1RF_1RG0LD_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_18803_04 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1RD_1RE---_1LF0RC_0LA0LG_1RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E F [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18803_05 : ~halts (TM_from_str "1RB0RA_0LC0LD_1RD1LB_1RE0LA_1RG1RF_1RG---_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18803_06 : ~halts (TM_from_str "1RB0RA_0LC0LD_1RF0RD_1LE0RF_0LB---_0RG---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_18803_07 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD0RB_1RD1RE_0RF1LG_1RA1RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_18803_08 : ~halts (TM_from_str "1RB0RA_0LC0LE_1RB1LD_1RD1RE_0RF1LG_1RA0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_18803_09 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD0RB_1RE1RF_1RA1RF_0RE1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=111 *)
Lemma sbc7_18803_10 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_1RE0LB_1RA1RF_0RE1LG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E A [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18803_11 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RB1LD_1RE1RF_1RA0RF_0RE1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18803_12 : ~halts (TM_from_str "1RB0RA_0LC0LG_1RD1LB_0RE0LF_1RF0LC_1LB0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18803_13 : ~halts (TM_from_str "1RB0RA_0LC0LG_1RD1LB_1RE0LA_1RF1RE_1LB0RD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18803_14 : ~halts (TM_from_str "1RB0RA_0LC0LG_1RD1LB_1RE0LF_1RF1RE_1LB0RD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.
