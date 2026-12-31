(* SBC7_20282.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20282) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20282_00 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LE1LD_1LE1LG_1RB1LB_0RA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LA_1RE1RD_1RE1RG_1LB1RB_0LA0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20282_01 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RD0LD_0RE0RF_1LB1RC_0LG---_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20282_02 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RE0LD_1LC1RD_---1RA_1RG0LB_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20282_03 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RE0LD_1LC1RD_---1RA_1RG0LB_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20282_04 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RE0LD_1LC1RD_---1RA_1RG0LB_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20282_05 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RE0LD_1LC1RD_---1RA_1RG0LB_1LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20282_06 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RE0LD_1LC1RD_---1RA_1RG0LB_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_20282_07 : ~halts (TM_from_str "1RB1RF_0LC0RB_1LE1LD_0LB0LD_0LF1LB_0RG---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1RE1RD_0RB0RD_0RF1RB_0LG---_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [1;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_20282_08 : ~halts (TM_from_str "1RB1RF_0LC0RB_1LE1LD_0LB0LD_0LF1LB_0RG---_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1RE1RD_0RB0RD_0RF1RB_0LG---_1LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [1;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_20282_09 : ~halts (TM_from_str "1RB1RF_0LC0RB_1LE1LD_0LB0LD_1RA1LB_0RG---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1RE1RD_0RB0RD_1LA1RB_0LG---_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [1;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20282_10 : ~halts (TM_from_str "1RB1RF_0LC0RB_1LF1LD_1LE---_1LA1LB_0RA1LG_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1RF1RD_1RE---_1RA1RB_0LA1RG_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20282_11 : ~halts (TM_from_str "1RB1RF_0LC0RC_---1LD_1LE0LB_1RA1RG_0RE0RA_1LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20282_12 : ~halts (TM_from_str "1RB1RF_0LC0RC_---1LD_1LE0LB_1RA1RG_0RE0RA_1RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_20282_13 : ~halts (TM_from_str "1RB1RF_0LC0RC_0LA1RD_1RE0RD_0LA0RA_1LG1LC_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20282_14 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RA1LD_0LE0LB_1RC0LC_0RG---_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.
