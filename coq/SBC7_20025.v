(* SBC7_20025.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20025) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20025_00 : ~halts (TM_from_str "1RB1RA_1LC1RF_---0LD_1LE1LC_1RA1RF_0RG0LD_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20025_01 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LE0LD_1LB1LC_1LF0RF_0RA0LG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20025_02 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LE0LD_1LB1RD_1LF0RF_0RA0LG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_20025_03 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LF1RD_---1RE_0RB0RC_1RE0LG_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C F [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20025_04 : ~halts (TM_from_str "1RB1RA_1LC1RF_0RF0LD_1LE1LC_1RA1RC_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20025_05 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LA0LD_0LE1LC_0RC1RG_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20025_06 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LA0LD_0LE1LC_1RC1RG_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20025_07 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LA0LD_1LE1LC_1RA1RC_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20025_08 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LA0LD_1LE1LC_1RA1RC_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20025_09 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LA0LD_1LE1LC_1RB1RC_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20025_10 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LA0LD_1LE1LC_1RB1RC_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_20025_11 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LA0LD_1LE1LC_1RE1RC_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_20025_12 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LA0LD_1LE1LC_1RE1RC_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_20025_13 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LE0RD_---0RC_1LF0RF_1LG0LB_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [1] [1;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20025_14 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RA0LD_0LE1LC_0RB1RG_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.
