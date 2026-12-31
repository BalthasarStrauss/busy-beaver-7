(* SBC7_12360.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12360) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12360_00 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RE0LD_1LB0RA_1RD1LF_1LE---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_12360_01 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF0LD_1RA0LE_1LC1RC_0LG1RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12360_02 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF0LD_1RA0LE_1LD1RC_1RB0LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12360_03 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF0LD_1RA0LE_1LD1RC_1RB0LF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12360_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF0LD_1RA0LE_1LD1RC_1RB0LG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=101 d1a=- *)
Lemma sbc7_12360_05 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF1LD_1LE0LB_1RF1LC_1RA0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_12360_06 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LB_1RE1RD_0RB0RF_0LE0RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_12360_07 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LB_1RE1RD_0RB0RF_1LB0RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_12360_08 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LB_1RE1RD_0RB0RF_1LC0RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12360_09 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LB_1RE1RD_0RF0RF_0RA0LE_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=01 d1=00 d1a=001 *)
Lemma sbc7_12360_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LB1LA_0RE0RE_0RF1RD_1RA---_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [0;0] [1;1] [0;0;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12360_11 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LB_1RE1LD_0RA1RF_0LB0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12360_12 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LD_1RA1RE_1LE0RF_---0LB_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12360_13 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LE0LD_1LC0RG_1LF1LE_1RA---_1RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=00 d1=01 d1a=1 *)
Lemma sbc7_12360_14 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LE1LA_1RF0RB_1RD1LC_1RA---_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1] [0] 15000%N. Qed.
