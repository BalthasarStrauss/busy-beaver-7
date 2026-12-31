(* SBC7_20387.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20387) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20387_00 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE0LD_1RA1LE_0RE0LF_1LC0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20387_01 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE0LD_1RE1LF_1RB0LA_0RF0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20387_02 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE0LD_1RE1LF_1RB1LA_0RF0LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20387_03 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_---0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20387_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20387_05 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RB0RF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20387_06 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1RA1LE_0RE0LF_1LC0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_20387_07 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF1LD_1LE0LB_0RE1LC_1RA0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1;1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20387_08 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RG0LD_1RA1LE_0RE0LF_1LC---_0LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20387_09 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RG0LD_1RE1LF_1RB1LA_0RF0LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20387_10 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD1LB_1RE0LB_1RF1RF_0RB0RA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E A [1] [1] [1;1] [1] [1;0;1;1] [1;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=011111 d1a=- *)
Lemma sbc7_20387_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LE0LD_1RA0LE_1RD0LF_1LC0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=011111 d1a=- *)
Lemma sbc7_20387_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LE0LD_1RA0LE_1RD0LF_1LC0RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20387_13 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LF0LD_0LE0LB_1RA1LF_1RF0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20387_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LF0LD_1RA0LB_1RA1LF_1RF0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
