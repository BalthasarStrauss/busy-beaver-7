(* SBC7_17333.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17333) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_17333_00 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LC_1RE1LB_1RE1RF_---0RA_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_17333_01 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LC_1RE1LB_1RE1RF_---1LA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17333_02 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LC0LD_---1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17333_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LD0RF_1RF1LE_0LG0LF_0RA---_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17333_04 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LD0RF_1RF1LE_0LG0LF_0RA---_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17333_05 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD---_1LA1LE_1LF0LF_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17333_06 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD1LF_1LE1RA_0LF0RB_0LA0RE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17333_07 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD1LF_1LE1RA_0LF0RB_0LA0RE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17333_08 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB---_0LC1LE_1LF1RF_1RA0RD_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17333_09 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB---_0LC1LE_1LF1RF_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17333_10 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB---_1LA1LE_1LF0LF_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17333_11 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB---_1RA1LE_1LF1LA_1RA0RD_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17333_12 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB---_1RC1LE_1LF0RB_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17333_13 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0LA_---0LE_1LF0LC_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17333_14 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RA_1LB1RE_0RF0LD_0RC1LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
