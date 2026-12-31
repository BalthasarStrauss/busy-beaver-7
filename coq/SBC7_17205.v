(* SBC7_17205.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17205) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17205_00 : ~halts (TM_from_str "1RB1RF_1LC1RC_0LA0LD_0LE1LC_1RE1RF_0RG---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_17205_01 : ~halts (TM_from_str "1RB1RF_1LC1RC_0LF0LD_0LE1LC_1RA0RD_1RE0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [1;1;0;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17205_02 : ~halts (TM_from_str "1RB1RF_1LC1RC_0RA0LD_1LE0LG_1RA1LG_1RB---_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17205_03 : ~halts (TM_from_str "1RB1RF_1LC1RC_0RA0LD_1LE0LG_1RA1RC_1RB---_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17205_04 : ~halts (TM_from_str "1RB1RF_1LC1RC_0RF0LD_1LE0LG_1RA1LG_1RB0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17205_05 : ~halts (TM_from_str "1RB1RF_1LC1RC_0RF0LD_1LE0LG_1RA1RC_1RB0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17205_06 : ~halts (TM_from_str "1RB1RF_1LC1RC_0RF0LD_1LE1LC_1RA1LG_1RB0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=1 *)
Lemma sbc7_17205_07 : ~halts (TM_from_str "1RB1RF_1LC1RC_1LF0LD_1LE1LC_1RE1RA_0LE1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [1] [1] [0;1] [1] [0;0;0;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17205_08 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LB1LD_1LE0LE_1RA0RC_---1RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17205_09 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LD0LD_1RE0LF_0LA0RF_0RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17205_10 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LD0LD_1RE0LF_0LA0RG_0RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17205_11 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LD0LD_1RE0LF_1LA0RG_0RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17205_12 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LD0LD_1RE0LG_0LA0RF_0RB---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17205_13 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LD0LD_1RE0LG_0LA0RF_0RB---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17205_14 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LD0LD_1RE0LG_0LA0RF_0RB---_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
