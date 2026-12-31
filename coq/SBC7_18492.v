(* SBC7_18492.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18492) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18492_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0RE1LD_0LG0LC_1RC---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18492_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0RE1LD_0LG0LC_1RC---_1RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18492_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_1RB1LE_0RE0LC_1RC---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18492_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_1RF1LE_0RE0LC_1RC---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_18492_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_1RF1LE_1RB0LC_0LE---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_18492_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_1RF1LE_1RB0LC_0LE---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18492_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LE_1RB0LE_1LA1RG_1RC---_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18492_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD---_1LE0RA_1LA0LD_0RA0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18492_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_0RE0LD_0LC0LF_0RG---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18492_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_0RE0LD_0LC0LF_0RG---_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18492_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18492_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18492_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18492_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18492_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
