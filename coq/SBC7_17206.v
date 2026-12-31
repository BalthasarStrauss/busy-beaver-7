(* SBC7_17206.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17206) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17206_00 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LD0RD_1RF0LE_0RB0LA_0RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17206_01 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RD0LD_1RE0LG_0LA0RF_0RB---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17206_02 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RD0LD_1RE0LG_0LA0RF_0RB---_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17206_03 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RF0LD_1RE0LF_0LA0RG_0RB0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17206_04 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RF0LD_1RE0LF_0LA0RG_0RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17206_05 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RG0LD_1RE0LG_0LA0RF_0RB---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17206_06 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RG0LD_1RE0LG_0LA0RF_0RB---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17206_07 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RG0LD_1RE0LG_0LA0RF_0RB---_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17206_08 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LA0LD_0LE0RB_1LC0RG_1RE0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0101 d1a=- *)
Lemma sbc7_17206_09 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LG0LD_1RA0LE_1LD1LC_0RB0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [1;0;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17206_10 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RD0LB_1LC1RE_1RF---_0RC0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17206_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_---0LD_1LE0LE_1RA0RG_0RG0RA_0LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17206_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_---0LD_1LE0LE_1RA0RG_1LB0RA_0LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17206_13 : ~halts (TM_from_str "1RB1RF_1LC1RE_---0LD_1LE1LG_0RA0RF_1RB0LB_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17206_14 : ~halts (TM_from_str "1RB1RF_1LC1RE_---1LD_0RE0LD_1RA0RE_1LB0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F E [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
