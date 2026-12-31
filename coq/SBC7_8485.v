(* SBC7_8485.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8485) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8485_00 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE1RB_0LA1LC_1RG0RD_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8485_01 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE1RB_0LA1LC_1RG0RD_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8485_02 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE1RB_0LA1LC_1RG0RD_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8485_03 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE1RB_0LA1LC_1RG0RD_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8485_04 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE1RB_0LA1LC_1RG0RD_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8485_05 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE1RB_0LA1LC_1RG0RD_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8485_06 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1RE0RB_0LA1LE_0RG0RD_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8485_07 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1RE0RB_0LA1LE_0RG0RD_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8485_08 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1RE0RB_0LA1LE_0RG0RD_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8485_09 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1RE0RB_0LA1LE_0RG0RD_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8485_10 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RG_1LE0RB_0LA1LF_0LA1RC_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8485_11 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LC_1LE1RA_0LF1RC_0LA0RG_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8485_12 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LG_1LE1RA_0LF0RG_0LA0RB_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8485_13 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LG_1LE1RA_0LF1RC_0LA0RB_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8485_14 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LG_1LE1RA_0LF1RC_0LA0RB_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
