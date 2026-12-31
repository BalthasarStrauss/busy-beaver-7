(* SBC7_17210.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17210) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17210_00 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RA0LD_0LE1LC_0RB1RA_1RB---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17210_01 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RA0LD_0LE1LC_0RB1RA_1RB---_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17210_02 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RA0LD_0LE1LC_0RB1RA_1RB---_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17210_03 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RA1LD_0RD0LE_0LB---_0RA0LG_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17210_04 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RD0LB_0LC1RE_1RF0RA_0RC0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17210_05 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RD0LB_1RA0RE_1LD1RF_0RC0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17210_06 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE1LD_0LB0LG_0RA0RE_1LC0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17210_07 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE1LD_1RC0LB_0RA0RE_1LC0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17210_08 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0LD_0LE1LD_1RE1RF_1RC0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17210_09 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0LF_1RE0LD_1LC0RG_1RG0RE_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17210_10 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0RA_0LE1LD_1RE1RF_0RG0RC_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17210_11 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0RF_1LE1RD_1RA1LC_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17210_12 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1RF_0LG0LE_0LA1LE_1RD0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17210_13 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1RG_1RA0LE_1LD1RE_1RG0RC_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17210_14 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0LD_1LE0LG_1RA0RE_1LG0RC_0LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F A [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
