(* SBC7_16317.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16317) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_16317_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RF_1RB0LA_0RE0LC_1RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_16317_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RF_1RB0LA_0RF0LC_1RB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16317_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RG_---0LA_1LF0LC_0RF1RC_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_16317_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RG_0LF0LA_1LD1RD_1RA---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_16317_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RG_1RB0LA_0RE1LF_0RG---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16317_05 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1LF_0LF0LA_0RE0LC_0RA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16317_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1LF_0RF0LA_0RE0LC_---1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16317_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1LF_0RF0LA_0RE0LC_---1RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16317_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1LF_0RF0LA_0RE0LC_---1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16317_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1LG_0LF0LA_0RE0LC_0RA0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16317_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RF_1RB1LE_1RA0LC_0RE0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_16317_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RA_1LA0RE_0RG0LF_1LA0LD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_16317_12 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RA_1LA0RE_1RG0LF_1LA0LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16317_13 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RG_0RE0RA_0LF0LF_1LA0LF_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_16317_14 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1LG_1LA0RE_1RG0LF_1LA0LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.
