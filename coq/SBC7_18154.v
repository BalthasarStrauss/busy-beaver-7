(* SBC7_18154.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18154) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18154_00 : ~halts (TM_from_str "1RB0LD_1RC0LD_0LB1RE_1LB1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18154_01 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD0LG_0LE0RG_0LF1RF_1LB---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18154_02 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD0LG_1LB0RG_0LF1RD_1LB---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18154_03 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB0RG_0RA1LE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18154_04 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_1RE0LB_0RF---_0RA1LG_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G B [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18154_05 : ~halts (TM_from_str "1RB0LD_1RC0LG_1RD0RE_1LE1RF_0LF1LA_0RC0RB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18154_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RC_1LE0LF_0RD0RB_1LA0LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18154_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LC0LE_1LA0LG_0RD0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18154_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LC0LE_1LA0LG_0RD1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18154_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LC0LE_1LA0LG_1LA0RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18154_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LC0LE_1LA0RB_0RG0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18154_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LC0LE_1LA0RB_0RG0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18154_12 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LC0LE_1LA1LG_0RD0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18154_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LE0LF_0RD0RC_1LA0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_18154_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0LG_1LE0RB_1LF0LA_0LC0LG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.
