(* SBC7_18883.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18883) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18883_00 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD---_0LE1LD_1RE1RF_1RG0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18883_01 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LA_0LB1LE_1RG0RA_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18883_02 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1RE1LA_0LB1LE_1RG0RA_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18883_03 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1LD_1RA1RF_1RG0RA_0LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18883_04 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1LD_1RE1RF_1RG0RA_0LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18883_05 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_1RG0RA_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18883_06 : ~halts (TM_from_str "1RB0RB_1RC1RG_0LD1RE_1RA1RE_1LF0RB_---0LC_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18883_07 : ~halts (TM_from_str "1RB0RB_1RC1RG_0LD1RE_1RD1RE_1LF0RB_---0LC_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18883_08 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_0LE1LA_0LF0LF_0LB1LF_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18883_09 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_0LE1LA_1RD0LF_0LB1LF_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18883_10 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LC0LD_---1LE_0LF1LE_1RF1RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18883_11 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LC0LD_0LE1LD_1RF1RG_1RE---_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18883_12 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RE_1RA0LE_1RB1LF_0RF0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18883_13 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RE_1RB0LE_1RB1LF_0RF0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18883_14 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RE_1RE1LE_1LF0LC_1RA1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [1;1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.
