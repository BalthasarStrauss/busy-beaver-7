(* SBC7_18215.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18215) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18215_00 : ~halts (TM_from_str "1RB---_1LC1RD_1LF0RD_1RG1LE_0RE0LC_1LA0LD_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18215_01 : ~halts (TM_from_str "1RB---_1LC1RD_1RB0LB_1RE1RF_1LA1LE_0RC0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_18215_02 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LB_1LE1LG_0RF0RC_0RB0RA_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18215_03 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0LD_0RB0LG_1RF0LD_0RB0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=01 *)
Lemma sbc7_18215_04 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0LD_1LC0RE_1RF1LG_0RB0RA_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=101 *)
Lemma sbc7_18215_05 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0LD_1RA1LC_1RF1LG_0RB0RA_0LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=101 *)
Lemma sbc7_18215_06 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0LD_1RA1LC_1RF1LG_0RB0RA_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18215_07 : ~halts (TM_from_str "1RB---_1LC1RE_0LE1LD_0RB0RG_1RD0LF_0RA0LG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18215_08 : ~halts (TM_from_str "1RB---_1LC1RE_0LE1LD_0RB1RF_1RG0LF_0RA0LD_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18215_09 : ~halts (TM_from_str "1RB---_1LC1RE_0LE1RD_0RB0RE_1RF0LG_0LC0RA_1LE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=1 *)
Lemma sbc7_18215_10 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_1LA1LC_1RF1RC_0RB0RF_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18215_11 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_1RA1LC_1RF0LD_0RB0RA_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18215_12 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_1RA1LC_1RF1RC_0RB0RA_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18215_13 : ~halts (TM_from_str "1RB---_1LC1RE_1RA1RD_0LF1LE_0RG0LD_1RC1LC_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18215_14 : ~halts (TM_from_str "1RB---_1LC1RE_1RB0LD_1LC0LD_1LF1RA_1RB0RG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
