(* SBC7_896.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 896) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_896_00 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_0LB0LG_0RA0RF_0LE0RA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_896_01 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_0LB0LG_0RA0RF_0LE0RF_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_896_02 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_0LB0LG_0RA0RF_1RB0RA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_896_03 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_0LB0LG_0RA0RF_1RB0RF_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_896_04 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_0LB0LG_0RD0RF_1RB0RA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_896_05 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_0LB0LG_0RF0RF_1RB0RA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_896_06 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_0LB0LG_1LC0RF_1RB0RA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_896_07 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_0LB0LG_1LD0RF_1RB0RA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_896_08 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_0LB0LG_1LG0RF_1RB0RA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_896_09 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_1RC0LB_1LC0RF_1RB0RA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_896_10 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_1RE0LE_0RB1LF_0LD0RE_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_896_11 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_1RE0LE_0RB1LF_0LD0RE_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101011 d1=011011 d1a=01 *)
Lemma sbc7_896_12 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE0LC_1RA1LG_0RA0RE_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_896_13 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1LC_0RD1RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_896_14 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1LC_0RD1RA_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
