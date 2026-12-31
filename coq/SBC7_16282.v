(* SBC7_16282.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16282) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16282_00 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LF1LD_1LE0LA_0LB0LD_0RA---_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RF1RD_1RE0RA_0RB0RD_0LA---_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16282_01 : ~halts (TM_from_str "1RB1LE_1LC0RG_0RA0LD_0RB0LF_0RD1RF_1LA0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16282_02 : ~halts (TM_from_str "1RB1LE_1LC0RG_0RE0LD_0LB0LE_1RG0LF_1RA---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_16282_03 : ~halts (TM_from_str "1RB1LE_1LC0RG_0RE0LD_0LE---_1LC0LF_1RF0RA_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_16282_04 : ~halts (TM_from_str "1RB1LE_1LC0RG_0RE0LD_0LE---_1LC0LF_1RF0RA_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16282_05 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA0LD_0RE---_0LF0RA_0LC1LD_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA0RD_0LE---_0RF0LA_0RC1RD_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16282_06 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1RD_---0RB_0LF0RG_1LA0LC_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1LD_---0LB_0RF0LG_1RA0RC_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E C [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16282_07 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1RD_---0RE_0LF0RG_1LA0LC_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1LD_---0LE_0RF0LG_1RA0RC_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16282_08 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1RD_---0RE_0LF0RG_1LA0LC_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1LD_---0LE_0RF0LG_1RA0RC_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16282_09 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD0LC_1RE0LC_---0RF_1RB0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16282_10 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD0LC_1RE0LC_---0RF_1RB0RA_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16282_11 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RE_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LE_0LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16282_12 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RF_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LF_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16282_13 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LF1LD_1LE---_0LB0LF_1LG0LA_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RF1RD_1RE---_0RB0RF_1RG0RA_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16282_14 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA0LD_1LC1RF_---1RF_0LC0RA_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
