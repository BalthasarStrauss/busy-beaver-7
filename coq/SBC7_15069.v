(* SBC7_15069.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15069) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15069_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1RC1LD_1RA1LB_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15069_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_1RC1LD_1RA1LB_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15069_02 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LC0LD_0LE1LD_1RE1RA_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15069_03 : ~halts (TM_from_str "1RB0RF_1RC0LD_1RD0LE_0LC1LF_0LA1RF_1LC1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15069_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_1RD0RG_1LE0RB_1LA0LA_0LD1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15069_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_1RD1RG_1LE0RB_1LA0LA_0LD1LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15069_06 : ~halts (TM_from_str "1RB0RF_1RC0LE_0LD---_0LF0LE_1RF1LD_0RG1RA_1LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15069_07 : ~halts (TM_from_str "1RB0RF_1RC0LE_0LD---_0LF0LE_1RF1LD_0RG1RA_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15069_08 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD1LF_1LA---_1RF1LB_1LG1RA_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15069_09 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LC1RD_1RA1LB_0RD1LE_0LE0RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15069_10 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LC1RD_1RA1LB_0RD1LE_0LE0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15069_11 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LC1RD_1RA1LB_0RD1LE_0LE1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15069_12 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LC1RD_1RA1LB_0RD1LE_1RA0RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15069_13 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LC1RD_1RA1LB_0RD1LE_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15069_14 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LC1RD_1RA1LB_0RD1LE_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
