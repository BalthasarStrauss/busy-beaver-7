(* SBC7_18646.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18646) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18646_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RC_0RA0LC_1LA---_1RG0LD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18646_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RC_0RA0LC_1LA---_1RG1RB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18646_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RD_0RB0LE_1LG1LA_0LA---_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18646_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RD_0RB0LE_1LG1LA_0LA---_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18646_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RD_0RB0LE_1LG1LA_0LA---_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18646_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RD_0RB0LE_1LG1LA_0LA---_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18646_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RD_0RB0LE_1LG1LA_0LA---_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18646_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RD_0RB0LE_1LG1LA_0LA---_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_18646_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RD_0RB0LE_1LG1LA_0LA---_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18646_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RD_0RB0LE_1LG1LA_0LA---_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18646_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RD_0RB0LE_1LG1LA_0LG---_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18646_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RD_0RB0LE_1LG1LA_0LG---_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18646_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RE_0LE1RA_1RF1LD_0RC1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_18646_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RG_---0LE_1LB1LA_0LA0LC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18646_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD---_0LE0RG_1LA1LE_1RD1RE_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
