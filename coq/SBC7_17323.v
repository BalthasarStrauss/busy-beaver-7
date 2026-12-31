(* SBC7_17323.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17323) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17323_00 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RA0LD_0LE1RD_0RC1LC_0RA0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17323_01 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LB_0LC1RE_1RB---_1LC0RA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17323_02 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LB_0LG1RE_1RB---_1LC0RA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17323_03 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LB_0RA1RE_1RB---_1LC0RA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17323_04 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LB_0RE1RE_1RB---_1LC0RA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17323_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LB_1LB1RE_1RB---_1LC0RA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17323_06 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LB_1LC1RE_1RB---_1LC0RA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17323_07 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LB_1LG1RE_1RB---_1LC0RA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17323_08 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LD_0LE0RF_1LA0LF_1RC0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17323_09 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LE1LC_0RB1RA_0RE1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C A F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17323_10 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_1LC1RB_---1RA_0RA0RA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17323_11 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_1LC1RB_---1RA_0RA0RA_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17323_12 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_1LC1RB_---1RA_1LB0RA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17323_13 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_1LC1RB_---1RA_1LB0RA_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17323_14 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_1LC1RD_---1RA_0RA0RA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
