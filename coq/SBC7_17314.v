(* SBC7_17314.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17314) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17314_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1RB_1RA0RA_1LC0RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17314_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0RE0RB_0LB0RA_0RE0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17314_02 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0RE0RB_0LB0RA_0RE0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17314_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1LC0RB_0LB0RA_0RE0LF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17314_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1LE0LB_0LB0RA_1RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17314_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1RC0LB_1RF1LE_1RA1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=010101 d1a=01 *)
Lemma sbc7_17314_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1LD_0LB1LD_0LF0RA_0LE0RB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B A [0] [1] [1;1;0] [1] [1;1;0;1;0;1] [0;1;0;1;0;1] [1;1;0;1;1;0] [0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17314_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1LD_0RD0LB_1LB0RA_0RE1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17314_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE1LD_0RD0LB_1LB0RA_0RE1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17314_09 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LD1LC_1RE0LB_0RA0RF_---1LE_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17314_10 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LD1LC_1RE0LB_0RA0RF_---1RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17314_11 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LE0LD_0RB---_1RF0LB_0RA0RA_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17314_12 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LE0LD_1LC0RB_1LF1RC_1RA---_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17314_13 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LE1LD_1LE---_1RF0LB_0RA0RA_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17314_14 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RA0LD_1LE0LD_0LF0LB_0RC0RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
