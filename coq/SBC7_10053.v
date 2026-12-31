(* SBC7_10053.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10053) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_10053_00 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RB_1RE1RG_0LA0RF_0LE1LD_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_10053_01 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RB_1RE1RG_0LA0RF_0LE1LD_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=011110 d1a=011 *)
Lemma sbc7_10053_02 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RC_1LE0RA_0LF0LB_0RG0LA_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=011110 d1a=011 *)
Lemma sbc7_10053_03 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RC_1LE0RA_0LF0RD_0RG0LA_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_10053_04 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RE_1RE0RB_1RF1LG_0LE0LA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;1;0;1] [1;1] [0;1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10053_05 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RF_1LE0RA_1RF1RF_0LA0RG_1LD0LG") c0.
Proof. solve_sbc7_vm 25000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_10053_06 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RG_1LE0RA_0LF0LC_1RG0LA_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_10053_07 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RG_1LE0RA_0LF1LE_1RG0LA_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10053_08 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RG_1LE0RB_0LA0LD_0LG0RE_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10053_09 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RG_1LE0RB_0LA0LD_1LG0RE_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_10053_10 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RG_1LE0RE_0LA0RG_0LD0RE_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_10053_11 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RG_1RE1RA_0LA0LA_0LE0LC_1LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_10053_12 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RG_1RE1RA_0LA0LA_0LE1RF_1LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_10053_13 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RG_1RE1RA_0LA0LF_0LE1RE_1LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_10053_14 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RG_1RE1RA_0LA0RF_0LE0LC_1LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.
