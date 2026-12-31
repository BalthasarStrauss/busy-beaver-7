(* SBC7_19535.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19535) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19535_00 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF0LD_0RE1RE_0LF0RG_1RG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19535_01 : ~halts (TM_from_str "1RB1LC_1LC1RD_1RA0LD_1RE0LA_0RB0LF_---0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19535_02 : ~halts (TM_from_str "1RB1LC_1LC1RD_1RA0LD_1RE0LA_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19535_03 : ~halts (TM_from_str "1RB1LC_1LC1RD_1RA0LD_1RE0LA_0RB0LF_0RG0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19535_04 : ~halts (TM_from_str "1RB1LC_1LC1RD_1RA0LD_1RE0LA_0RB0RF_0LF0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19535_05 : ~halts (TM_from_str "1RB1LC_1LC1RD_1RA0LD_1RE0LA_0RB1LF_---0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19535_06 : ~halts (TM_from_str "1RB1LC_1LC1RD_1RA0LD_1RE0LA_0RB1LF_0RB0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19535_07 : ~halts (TM_from_str "1RB1LC_1LC1RD_1RE0RD_0RE0LE_1LF0RA_0LB0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19535_08 : ~halts (TM_from_str "1RB1LC_1LC1RD_1RF0LD_1RE0LA_0RB0LG_0RE1LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19535_09 : ~halts (TM_from_str "1RB1LC_1LC1RE_---0LD_0LE0LA_1RF0LA_0RG---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19535_10 : ~halts (TM_from_str "1RB1LC_1LC1RE_---0LD_0LE0LF_1RF0LA_0RG1LC_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19535_11 : ~halts (TM_from_str "1RB1LC_1LC1RE_---0LD_0LE1LB_1RF0LA_0RG---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19535_12 : ~halts (TM_from_str "1RB1LC_1LC1RE_---0LD_0LE1LF_1RF0LA_0RG1LG_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19535_13 : ~halts (TM_from_str "1RB1LC_1LC1RE_---0LD_0LE1LF_1RF0LA_0RG1RE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19535_14 : ~halts (TM_from_str "1RB1LC_1LC1RE_---0LD_0LE1LG_1RF0LA_0RG0LB_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.
