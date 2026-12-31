(* SBC7_19537.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19537) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19537_00 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RA0LD_0LE0LA_1RF0LA_0RG---_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19537_01 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RA0LD_0LE0LC_1RF0LA_0RG---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19537_02 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RA0LD_0LE1LB_1RF0LA_0RG---_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19537_03 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RA0LD_0LE1RD_1RF0LA_0RG---_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19537_04 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE0LA_1RC0LA_1RB0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19537_05 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE0LA_1RC0LA_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19537_06 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE0LA_1RF0LA_0RA0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19537_07 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE0LA_1RF0LA_0RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19537_08 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE0LA_1RF0LA_0RA0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19537_09 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE0LG_1RC0LA_1RB0RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19537_10 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE0LG_1RF0LA_0RA0RF_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19537_11 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE1LB_1RC0LA_1RB0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19537_12 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE1LB_1RC0LA_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19537_13 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE1LB_1RF0LA_0RA0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19537_14 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE1LB_1RF0LA_0RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.
