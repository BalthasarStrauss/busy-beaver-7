(* SBC7_12489.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12489) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12489_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RF_1RB0LE_0LF0LC_1LB0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1 *)
Lemma sbc7_12489_01 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RF_1RB0LE_0LF1RE_1LB0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12489_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LD_0LC1LE_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12489_03 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_0LC---_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12489_04 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_0LC0RF_0LF1LE_1RF1RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12489_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_0LC1RB_0LF1LE_1RC1RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12489_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_0LE---_0LF1LE_1RF1RB_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12489_07 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_0LE---_0LF1LE_1RF1RB_1LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12489_08 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_0LE---_0LF1LE_1RF1RB_1LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12489_09 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_0LE---_0LF1LE_1RF1RB_1RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12489_10 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_0LE---_0LF1LE_1RF1RB_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12489_11 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_1LC0LF_1RA1LD_1RC1RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12489_12 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_1LC0LG_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12489_13 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_1LC1LF_1RA1LD_1RC0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12489_14 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_1LC1LF_1RA1LD_1RF0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.
