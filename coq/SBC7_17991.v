(* SBC7_17991.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17991) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17991_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1LD_0RC0LB_1RB1RA_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17991_01 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RG_0LB0LD_0LB0RA_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17991_02 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_0RA1RE_1RC1RF_1RG0RG_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17991_03 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1RA1RE_1RF1RG_0RD0RE_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17991_04 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LC_0LE1RA_1LC1RF_0RD0RG_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17991_05 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LC_0RE1LG_0LF1RA_1LC0RD_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17991_06 : ~halts (TM_from_str "1RB---_1LC1LG_1RF0LD_1RE0LD_0RF1RF_0LB1RA_0RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_17991_07 : ~halts (TM_from_str "1RB---_1LC1RC_0RD1RC_1RE1RF_0LF0RA_1LD1LG_0LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_17991_08 : ~halts (TM_from_str "1RB---_1LC1RC_0RD1RC_1RE1RF_0LF0RA_1LG0RE_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17991_09 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1RE_1RG0RF_1RB0RD_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17991_10 : ~halts (TM_from_str "1RB---_1LC1RE_1LA0LD_0LB1LC_1RF1RE_1LC0RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17991_11 : ~halts (TM_from_str "1RB---_1LC1RE_1RG0LD_0RE1RG_0LF0RA_1LC0RD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17991_12 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB0LF_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17991_13 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB0RG_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17991_14 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LD_0LE1LD_1RA1RF_1RC0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
