(* SBC7_18470.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18470) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18470_00 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RD0LB_1LC1RE_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18470_01 : ~halts (TM_from_str "1RB0LD_1LC1RC_0RF0LD_1LE1LA_1RE1RA_1RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18470_02 : ~halts (TM_from_str "1RB0LD_1LC1RC_0RF0LD_1LE1LA_1RE1RA_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18470_03 : ~halts (TM_from_str "1RB0LD_1LC1RC_0RF0LD_1LE1LA_1RE1RA_1RB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18470_04 : ~halts (TM_from_str "1RB0LD_1LC1RC_0RF0LD_1LE1LC_1RE1RA_1RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18470_05 : ~halts (TM_from_str "1RB0LD_1LC1RC_0RF0LD_1LE1LC_1RE1RA_1RB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18470_06 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RE0LD_1LA1RB_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18470_07 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RE0LD_1LA1RB_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18470_08 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RE0LD_1LA1RD_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18470_09 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RE0LD_1LA1RD_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18470_10 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RE1RA_1LA1RD_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18470_11 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RE1RA_1LA1RD_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_18470_12 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RF1LA_0LG1LE_1RB0LE_---0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C B [1] [1] [0;1;1] [1] [0;0;1;0;1;1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18470_13 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LD0RA_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18470_14 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LD0RA_1RE0LF_0RB0RF_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
