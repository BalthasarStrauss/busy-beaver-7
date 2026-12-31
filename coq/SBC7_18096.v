(* SBC7_18096.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18096) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18096_00 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_1RE0LB_0RB---_0RA1LE_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18096_01 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_1RE0LB_0RB---_0RA1LG_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18096_02 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_1RE0LB_0RB---_0RA1RB_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18096_03 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_1RE0LB_0RF---_0RA1RB_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_18096_04 : ~halts (TM_from_str "1RB0LD_1RC0LG_1RD0RF_1LE0RB_0LC0LA_0LC0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [0] [1] [0;0;1;1] [0;0;1;0] [0;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18096_05 : ~halts (TM_from_str "1RB0LD_1RC0LG_1RD1RF_1LE0RB_0LC0LA_1LE0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18096_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RE_1LE0LF_0RD0RB_1LA0LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18096_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LC0LE_1LA0LG_1LA0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18096_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LC0LE_1LA0LG_1LA1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110011 d1=110111 d1a=101 *)
Lemma sbc7_18096_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_0LE1RD_1RG0LF_1RF1LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E A [1] [1] [0;0;1] [1] [1;1;0;0;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_18096_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0LG_1LE0RB_1LF0LA_0LC1LG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_18096_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1LG_1LE0RB_1LF0LA_0LC1RD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18096_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RG_1LE0LF_1LA0LA_0RD---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18096_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LA0LD_1RF0RG_1RC1LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A B E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18096_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RG_0LF1LE_0RE0LC_---1RA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
