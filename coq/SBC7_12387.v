(* SBC7_12387.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12387) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12387_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RC0LD_1LE1LC_1RB1RA_1RE1RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12387_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RC0LD_1LE1LC_1RF1RE_1RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_12387_02 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RC1RD_1RF1LE_0RF0LD_1RA0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12387_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LC_0LE0RA_1LB1LC_0RD0RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12387_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LC_0LE0RA_1LB1LC_0RD1LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12387_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LC_0LE0RA_1RA1LC_0RD1LB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12387_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LC_0LE0RA_1RA1LC_0RD1LE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_12387_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LC_0LE0RA_1RA1LC_1RA0RD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12387_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LD_0LE1LG_1LA---_1RG0LB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12387_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LD_0LE1LG_1LF---_1RG0LB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111011 d1a=111 *)
Lemma sbc7_12387_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LD_1LE1LE_0LF0RF_1RG0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;0;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_12387_11 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LD_1LE1LG_0LF---_1RG0LB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12387_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0RB0LB_1RF1LE_1RA1RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12387_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0RB0LB_1RF1LE_1RA1RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12387_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0RB0LB_1RF1LE_1RA1RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
