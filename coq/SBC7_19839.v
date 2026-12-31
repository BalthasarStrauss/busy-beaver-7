(* SBC7_19839.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19839) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_19839_00 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD1RB_1RA1LD_0RB0LC_0RE1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19839_01 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RA_0LG0LA_0RF---_0RC0LC_1LF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19839_02 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RA_0LG0LE_1RG0LF_1LD---_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19839_03 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RA_0LG0LE_1RG0LF_1LD---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19839_04 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RA_1RB0LA_0RE0LC_0LF0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19839_05 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RA_1RB0LA_0RE0LC_0LG---_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19839_06 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RA_1RB0LA_0RE0LC_0LG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [0;1] [1] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19839_07 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RA_1RB0LA_0RE0LC_0LG---_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19839_08 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RA_1RB0LA_0RE0LC_1LF0RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19839_09 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RA_1RF0LA_0RE0LC_0LF0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19839_10 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0LF_1LE1RE_0RG1LB_---0LA_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_19839_11 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD1LG_0LA---_1LB0RB_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19839_12 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD1RF_0LA---_0LA1LE_0RB0RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19839_13 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD1RF_0LA---_0LA1LE_0RB0RG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19839_14 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_0LF0LA_0RE0LC_0RA---_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
