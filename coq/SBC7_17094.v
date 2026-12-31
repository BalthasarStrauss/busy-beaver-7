(* SBC7_17094.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17094) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17094_00 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RA0RA_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17094_01 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RA0RA_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17094_02 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RA0RA_1RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17094_03 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RC0RA_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17094_04 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RC0RA_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17094_05 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RC0RA_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17094_06 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RC0RA_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17094_07 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RC0RA_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17094_08 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RC0RA_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17094_09 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RC0RC_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17094_10 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_0RG0RF_1RE0RA_1RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17094_11 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_1RG0RF_1RA0RA_0LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17094_12 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_1RG0RF_1RA0RA_0LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17094_13 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RE_0LA1LD_1RG0RF_1RE0RA_0LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17094_14 : ~halts (TM_from_str "1RB1RE_1RC---_0RD0RB_1LE0RA_1LA0LF_1LG0LF_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
