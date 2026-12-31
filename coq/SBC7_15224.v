(* SBC7_15224.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15224) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15224_00 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD0RF_1LE0RB_1LC0LE_0RA0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15224_01 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD---_1LE0LE_1RG1LF_0LG0LE_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15224_02 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD---_1LF0LE_1RG1LD_1RF1RA_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15224_03 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD---_1LF0LE_1RG1LD_1RF1RA_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15224_04 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD0RE_0LA1LB_1RA0RF_1LC---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15224_05 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD0RE_0LA1LB_1RA0RF_1LC---_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15224_06 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD0RE_1LB0RC_1RA0RF_1LC---_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15224_07 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD0RE_1LB1LB_1RA0RF_1LC---_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15224_08 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD0RE_1RC1LB_1RA0RF_1LC---_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15224_09 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD0RF_1RF1RE_1LB0LE_1RA1RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15224_10 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD1RF_---0LE_0RF1LE_1RA1LB_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15224_11 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD1RF_---0LE_0RF1LE_1RA1LB_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15224_12 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD---_0LE0LE_1RG0RF_0LC1LG_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15224_13 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD---_0LE0RE_1RG0RF_0LC1LG_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15224_14 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD---_0RG0LE_1RG0RF_0LC1LG_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
