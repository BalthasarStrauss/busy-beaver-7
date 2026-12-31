(* SBC7_18875.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18875) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18875_00 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LG0LD_0LE1LD_1RE1RF_1RC0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=100110 d1a=11 *)
Lemma sbc7_18875_01 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LG1LD_1RE0LB_---1RF_0RG0LF_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18875_02 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LG0LD_0LE1LD_1RA1RF_1RC0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18875_03 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LG0LD_0LE1LD_1RA1RF_1RC0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18875_04 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LG0LD_0LE1LD_1RA1RF_1RC0RA_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18875_05 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LG0LD_0LE1LD_1RE1RF_1RC0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18875_06 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LG0LD_0LE1LD_1RE1RF_1RC0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18875_07 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LG0LD_0LE1LD_1RE1RF_1RC0RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18875_08 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LG0LD_0LE1LD_1RE1RF_1RC0RA_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18875_09 : ~halts (TM_from_str "1RB0RB_1LC1RG_---0LD_0LE0RF_1RD1LE_1LA1LD_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18875_10 : ~halts (TM_from_str "1RB0RB_1LC1RG_---1LD_0LE0LE_0LF1LE_1RF1RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18875_11 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LE1LD_0RE0RE_1RF0LB_1RB1LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18875_12 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RD0LC_0LE---_0LF1LE_1RF1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18875_13 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RB_0LC0RF_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18875_14 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RB_0LC1RF_1LD---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
