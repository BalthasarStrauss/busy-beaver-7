(* SBC7_14944.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14944) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14944_00 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD0RA_1LG1LA_0LC0RF_1LE---_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14944_01 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD0RA_1LG1RE_1LF---_0RB0LA_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14944_02 : ~halts (TM_from_str "1RB0RE_1RC0LC_0RD1LC_1LE1RF_0LB---_1RA0RG_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14944_03 : ~halts (TM_from_str "1RB0RE_1RC0LC_0RD1LC_1LE1RF_0LB---_1RA0RG_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14944_04 : ~halts (TM_from_str "1RB0RE_1RC0LC_0RD1LG_0LE1RB_0RF---_1LG1RB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14944_05 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_0LF0LA_0LD---_1LG1RC_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14944_06 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_0RF0LA_0LC---_1LG0LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14944_07 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_1RE0LA_0LC0LF_---1LG_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_14944_08 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RF_1RD0LE_1LG0RF_1RA---_0LD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14944_09 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD1LE_0LF0LA_1LF1RG_0RB1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14944_10 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD1RE_1LA0LD_0RF0LC_1RC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14944_11 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD1RF_0LE1LD_1RA1RG_1RG---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14944_12 : ~halts (TM_from_str "1RB0RE_1RC0LC_1RD0LF_1LE0LA_1RB0LB_1RD0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14944_13 : ~halts (TM_from_str "1RB0RE_1RC0LC_1RD0LF_1LE0RG_0RD1LA_1LC0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14944_14 : ~halts (TM_from_str "1RB0RE_1RC0LC_1RD1RG_1LA0LF_1RD1LF_0LB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
