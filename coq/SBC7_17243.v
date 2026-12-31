(* SBC7_17243.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17243) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17243_00 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0RD_0RE---_1LC1RF_0RC1LA_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17243_01 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0RD_0RE---_1LC1RF_0RC1RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17243_02 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0RD_0RE---_1LC1RF_0RC1RG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17243_03 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0RD_1LE0RF_1RD1RG_0RB0LC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17243_04 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA1LD_0RB0LB_0RF0LE_1RA---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17243_05 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA1LD_0RB0LD_1RF---_1LD0RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17243_06 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LD0RB_1RB0LE_0RF0LF_1LB1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17243_07 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LD0RD_1RE0LF_1RC1LG_1LA0LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17243_08 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LD1RC_1RB0LC_1LF---_1RA0RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17243_09 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LF1RD_1RE0LE_0RC1LF_0LD0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_17243_10 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RA1LD_1LB0LE_0LB0RF_0RC0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17243_11 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RD0LB_1RA1RF_1LF0RA_0LB---_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17243_12 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RD1LC_0RA0LE_0RA0RF_1LB---_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17243_13 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RF1RD_1LB1RC_0RG0LD_0LA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17243_14 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RG0LD_1LA---_1RF1LG_1LC0RE_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LE_1LG0RD_1RA---_1LF1RG_1RC0LE_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
