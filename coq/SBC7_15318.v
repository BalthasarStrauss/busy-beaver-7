(* SBC7_15318.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15318) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15318_00 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0RF_1RD1RA_0RG0LC_0RB1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15318_01 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0RF_1RD1RA_0RG0LC_0RB1RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15318_02 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD---_1LA1RE_0RC0RF_0LG0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15318_03 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD---_1LA1RF_0RC0LA_0RC0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15318_04 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD---_1LA1RF_0RG0LA_0RC0RG_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15318_05 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD---_1LA1RF_0RG0LA_0RC0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15318_06 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RB_1LA1RF_0RC0LA_0RG0RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15318_07 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RB_1LA1RF_0RC0LA_1RG0RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15318_08 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RB_1LA1RF_0RG0LA_0RG0RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15318_09 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RB_1LA1RF_0RG0LA_1RG0RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15318_10 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RB_1LA1RF_1RG0LA_1RG0RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15318_11 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RF_1LA1RG_---1LF_0LG1LA_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15318_12 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RF_0LA1LC_0LC0LA_0RB0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15318_13 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RF_0LA1LC_0RB0LA_0RB0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15318_14 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RF_1LE0LA_1LD1RE_0RC0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
