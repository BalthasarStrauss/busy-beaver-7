(* SBC7_19172.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19172) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19172_00 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0RA_0RE0LD_0LC1LB_0LE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0001 d1a=001 *)
Lemma sbc7_19172_01 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1LE_0LC0LC_1LF0RA_1RE0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [1] [1;0] [1] [1;1;0;1] [0;0;0;1] [1;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19172_02 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD---_1RF1LE_1LA0LC_1LD1LE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_19172_03 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LC0LD_0LF1LE_1RD0LD_1RF1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D F B [0] [1] [1;0;1;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19172_04 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LC_1RF0RE_1LC1LE_0LA0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19172_05 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RD_1LE0LD_1RF1LD_---0RB_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19172_06 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RE_1RE1LD_1RA0LF_0RC1LB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19172_07 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0LE_0LC---_0LF1LE_1RA1RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19172_08 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0LE_1LC---_0LF1LE_1RF1RB_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19172_09 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0LF_1LE---_1LA0LF_0LB1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19172_10 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0LF_1LE---_1LA0LF_0RE1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19172_11 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0LF_1LE---_1LA0LF_0RF1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19172_12 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0RD_1LE0LD_1RF1LD_---0RB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19172_13 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0RD_1LE0LD_1RF1LD_---0RB_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19172_14 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0RD_1LE0LD_1RF1LD_---0RB_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
