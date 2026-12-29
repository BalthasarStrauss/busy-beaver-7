(* SBC7_679.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 679) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_679_00 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_0LE1RB_1RD1LC_1RB0RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_679_01 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_0LE1RE_1LC1LC_1RB0RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_679_02 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1LE0RA_1RF0LG_1RD1RA_1LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_679_03 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1LE0RA_1RF0LG_1RD1RA_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_679_04 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1LE0RF_0LC0LD_1RG1RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_679_05 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RE1LF_0RF1RA_0LG0LD_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_679_06 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE0LC_0RF0LE_0LG0RA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_679_07 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE0LC_0RG0LB_0LG1RF_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_679_08 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE0RG_0RF0LE_0LB0RA_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_679_09 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE0RG_0RF0LE_0LB0RA_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_679_10 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE0RG_0RF0LE_0LB0RA_1RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_679_11 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1LG_0RF0LB_1LD0RA_1RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_679_12 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1LG_0RF0LE_0LB0RA_0RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_679_13 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RB_0RF0LB_0LG0RA_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_679_14 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RB_0RF0LB_1LG0RA_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
