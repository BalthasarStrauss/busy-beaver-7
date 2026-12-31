(* SBC7_14503.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14503) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14503_00 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD1RD_0RF1LE_---0LF_1RA1LG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14503_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LE0LD_1LE1RC_1RA0LD_1RG---_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14503_02 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_0LE---_1RC0LC_1RG1RD_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14503_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_0LE---_1RC0LC_1RG1RD_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14503_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_0LE0LE_1RC0LC_1RG---_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14503_05 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_0LE0LG_1RC0LC_1RG---_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14503_06 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_0LE0RB_1RC0LC_1RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_14503_07 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_0LE0RB_1RC0LC_1RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [0] [0] [0;1;0;1] [0] [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_14503_08 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_0LE0RB_1RC0LC_1RD0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [0] [0] [0;1;0;1] [0] [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14503_09 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_0LE0RB_1RC0LC_1RD1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14503_10 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_0LE0RC_1RC0LC_1RD0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14503_11 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_0LE0RC_1RC0LC_1RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14503_12 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_0LE0RD_1RC0LC_1RG---_1RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14503_13 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_0LE1RC_1RC0LC_1RG---_1RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14503_14 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_1LE0LC_1RA1RC_1RG---_1RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
