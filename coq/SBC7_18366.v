(* SBC7_18366.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18366) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18366_00 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LF_1LA0RB_1RA0RG_1LA---_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18366_01 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LF_1LA0RD_1RA0RG_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18366_02 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LF_1LA0RF_1RA0RG_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18366_03 : ~halts (TM_from_str "1RB0LC_0RC0RE_0RD1LE_1LB1RA_0LF0RG_0LA1RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18366_04 : ~halts (TM_from_str "1RB0LC_0RC0RE_0RD1LF_1LE1RA_0RC0RB_0LG---_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18366_05 : ~halts (TM_from_str "1RB0LC_0RC0RE_0RD1LG_1LE1RA_0LF0RB_0LA1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18366_06 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RA_0LE0LG_1RF1LF_0RA1RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_18366_07 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE0LA_0RA1LE_1RG---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18366_08 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE0LG_0RA1LE_1RC---_1RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18366_09 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE0LG_0RA1LE_1RC---_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_18366_10 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RG_0LE0LA_0RA1LE_1RC---_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_18366_11 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RG_0LE0LG_0RA1LE_1RC---_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18366_12 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD1RE_0LE0RA_1RF1LD_0RC1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18366_13 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD0RA_1RE---_1LF0LC_1RC0LE_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18366_14 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD0RA_1RE---_1LF0LC_1RC0LE_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
