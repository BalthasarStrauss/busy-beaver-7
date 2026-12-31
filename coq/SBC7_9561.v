(* SBC7_9561.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9561) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9561_00 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RF_0LD0LA_0LA1LE_0RC0RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9561_01 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RF_0LD0LA_0LA1LE_0RC0RG_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9561_02 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RF_0LE0RB_0LA1LE_0RC0RG_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9561_03 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RF_0LE0RB_0LA1LE_0RC0RG_0LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9561_04 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RF_0LE0RB_0LA1LE_0RC0RG_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9561_05 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RF_0LE0RB_0LA1LE_0RC0RG_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9561_06 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RF_0LE0RB_0LA1LE_0RC0RG_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9561_07 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RF_1LA0RG_0LA1LE_0RA1RG_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9561_08 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RF_1LE0RG_0LA1LE_0RA1RG_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9561_09 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RF_1RE0RG_0LA1LE_0RA1RG_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101100 d1=101110 d1a=1 *)
Lemma sbc7_9561_10 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RG_0RE0RC_0LF0RB_0LC0LG_1LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9561_11 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RG_1LE0RC_1RF0LE_0LA1LF_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9561_12 : ~halts (TM_from_str "1RB1LE_1RC0LA_0LD1RF_0RA0LA_0LA1LE_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9561_13 : ~halts (TM_from_str "1RB1LE_1RC0LA_0LD1RF_0RA0LE_0LA1LE_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9561_14 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD---_1LE1RF_0LB0RG_1RG1RB_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.
