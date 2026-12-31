(* SBC7_9559.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9559) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9559_00 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LD_0LA0RG_1RF1RE_0LG0LG_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9559_01 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LD_0LA0RG_1RF1RE_1LD0LG_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9559_02 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RB_0LA0RG_0RF1RE_1LD0LF_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9559_03 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RB_0LA0RG_1RF1RE_1LD0LG_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9559_04 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_1LE0RG_0LG0LF_0LA1LE_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9559_05 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_1LE0RG_0LG0LF_0LA1RF_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9559_06 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RF_0LA0RG_1RF1RE_0LG0LG_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=010111 d1a=- *)
Lemma sbc7_9559_07 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RF_1LA0RA_0LF0RC_1RG1LE_0LG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=00 d1a=1 *)
Lemma sbc7_9559_08 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RF_1LE0RG_1LD0LA_1RE1RC_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [0;0] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9559_09 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1LA0RF_1RF0LE_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9559_10 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1LE1RE_0RC0LF_0LA1LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9559_11 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1LE1RE_0RC0LF_0LA1LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_9559_12 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1LE1RE_0RC0LF_0LA1LG_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9559_13 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1LE1RE_0RC0LF_0LA1RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9559_14 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1LE1RE_0RC0LF_0LA1RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
