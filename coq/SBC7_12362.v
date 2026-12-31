(* SBC7_12362.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12362) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12362_00 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE0LD_1RE1LF_1RB0RA_0RA0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12362_01 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE0LD_1RE1LF_1RB0RE_0RA0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12362_02 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE1LD_0LB1LD_1LF0RF_0RA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12362_03 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE1LD_0LB1LD_1RC0RF_0RA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12362_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE1LD_0LB1LD_1RD0RF_0RA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12362_05 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE1LD_0LB1LD_1RG0RF_0RA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12362_06 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE1RD_0LB1LD_1LD0RF_0RA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12362_07 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE1RD_0LB1LD_1LF0RF_0RA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12362_08 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE1RD_0LB1LD_1RD0RF_0RA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12362_09 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE1RD_0LB1LD_1RG0RF_0RA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12362_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1RA0LE_1LC1LD_---1RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_12362_11 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF1LD_0LE0LB_1LC1LB_0RA0RF_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=11101 *)
Lemma sbc7_12362_12 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF1LD_0RE0LD_0LB0LE_1RA0RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_12362_13 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF1LD_1LE0LB_1RF1LC_1RA0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12362_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_---0LD_1LE1LG_1RF1RE_0RD1RA_1LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
