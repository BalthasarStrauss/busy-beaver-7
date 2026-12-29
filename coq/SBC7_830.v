(* SBC7_830.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 830) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_830_00 : ~halts (TM_from_str "1RB---_1LC1RC_0RF0LD_1LE0LG_1RF1LG_1RB1RA_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_830_01 : ~halts (TM_from_str "1RB---_1LC1RC_0RF0LD_1LE0LG_1RF1RC_0RD1RA_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_830_02 : ~halts (TM_from_str "1RB---_1LC1RC_0RF0LD_1LE1LG_1RF1RC_0RD1RA_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_830_03 : ~halts (TM_from_str "1RB---_1LC1RC_0RF0LD_1LE1LG_1RF1RG_0RD1RA_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_830_04 : ~halts (TM_from_str "1RB---_1LC1RC_0RF1RD_0RA1LE_1RG0LB_0RG0LE_0LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_830_05 : ~halts (TM_from_str "1RB---_1LC1RC_0RF1RD_0RA1LE_1RG0LB_0RG0LE_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_830_06 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE0LF_1RF1LC_1RA1RB_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_830_07 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE0RF_1RF1LC_0RA0LF_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_830_08 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LC_1RF1LC_1RA---_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_830_09 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LC_1RF1LC_1RA0LG_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_830_10 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LC_1RF1LC_1RF1RC_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_830_11 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LC_1RF1LC_1RG---_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_830_12 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LC_1RF1LF_1RA0LD_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_830_13 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LC_1RF1LF_1RG0LD_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_830_14 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LF_1RF1LC_1RA0LD_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
