(* SBC7_13335.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13335) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13335_00 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LA1LA_0RG0RE_1RF---_0RB1RA_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D A [1] [1] [1;0;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_13335_01 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LE0LD_0RE0RG_0LF0RA_1RA1RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13335_02 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LG0LD_0RE1LE_0LF0RA_1RA0RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13335_03 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RD1RA_1LA1RE_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13335_04 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RD1RA_1LA1RE_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13335_05 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RE1RA_1LA---_1RG0RF_0LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13335_06 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RE1RA_1LA---_1RG1RF_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13335_07 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_1LE1LG_0RF0RA_1RB1RA_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13335_08 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD0RA_0LE0LE_1RF1RA_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13335_09 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD0RA_0LE0RC_1RF1RA_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13335_10 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD0RA_0LE0RC_1RF1RB_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13335_11 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD0RA_0LE0RF_1RF1RB_0RG---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13335_12 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD0RA_0LE1LB_1RF1RB_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13335_13 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD0RA_0LE1RB_1RF1RA_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13335_14 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD0RA_0LE1RB_1RF1RB_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
