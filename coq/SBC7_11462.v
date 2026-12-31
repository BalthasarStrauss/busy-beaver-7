(* SBC7_11462.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11462) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11462_00 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD1LE_0LE1RF_0LB0RC_0RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11462_01 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD1LE_0LE1RF_0LB0RC_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11462_02 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD1LE_0LE1RF_0LB0RC_0RA0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11462_03 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD1LE_0LE1RF_0LB0RC_0RA0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11462_04 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD1LE_0LE1RF_0LB0RC_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11462_05 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD1LE_0LE1RF_0LB0RC_0RA1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_11462_06 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD1RA_0RE0RC_0RF0LF_1LG---_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11462_07 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LA1RD_0LE0RC_1LG0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11462_08 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LD1RG_0RF1LE_1LB0LC_---0RE_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11462_09 : ~halts (TM_from_str "1RB1RD_1RC1LB_1RD1RD_1LE0RA_0RA0LF_1RA0LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11462_10 : ~halts (TM_from_str "1RB1RD_1RC1LB_1RD1RD_1LE0RA_0RC0LF_1RA0LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11462_11 : ~halts (TM_from_str "1RB1RD_1RC1LB_1RD1RD_1LE0RA_1LC0LF_1RA0LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11462_12 : ~halts (TM_from_str "1RB1RD_1RC1LC_0LD0LE_1RG1LC_0RB0LF_0RB---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11462_13 : ~halts (TM_from_str "1RB1RD_1RC1LC_0LD0LE_1RG1LC_0RB1LF_0LD---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11462_14 : ~halts (TM_from_str "1RB1RD_1RC1LC_0LD0LE_1RG1LC_0RB1LF_0RB---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
