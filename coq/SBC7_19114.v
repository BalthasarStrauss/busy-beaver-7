(* SBC7_19114.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19114) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19114_00 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA0LD_1RA1LE_1RF1LE_1RB0LG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19114_01 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RB0LD_1RA0LE_0LF0LE_0RB1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19114_02 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE0LD_1RA1LE_0RE0LF_1LC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19114_03 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1LC0LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19114_04 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RB0LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19114_05 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RB0LG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19114_06 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RB0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19114_07 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RB0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19114_08 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19114_09 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19114_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RB1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19114_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RF0LD_1RA1LE_0RE0LF_1LC0LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_19114_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_---0LD_1LA1LG_1RA0LB_0LE1RE_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_19114_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_---0LD_1LA1LG_1RA0LB_0LF1RE_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19114_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_---0RD_1RF1LA_1RD0LF_1LG1RA_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
