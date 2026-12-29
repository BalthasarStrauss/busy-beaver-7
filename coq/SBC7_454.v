(* SBC7_454.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 454) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_454_00 : ~halts (TM_from_str "1RB---_0LC1RC_1RE1LD_0LB1LC_1RB1RF_0RG0RE_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1111 d1a=- *)
Lemma sbc7_454_01 : ~halts (TM_from_str "1RB---_0LC1RC_1RF0LD_1RA0LE_1LC1LD_1RG0RF_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_454_02 : ~halts (TM_from_str "1RB---_0LC1RD_0LG0LD_0RE0LC_1RF0RD_1RC0RG_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_454_03 : ~halts (TM_from_str "1RB---_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_454_04 : ~halts (TM_from_str "1RB---_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_454_05 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LD_0RE0LF_1RG1RA_0LC1LE_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_454_06 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_0RE0LF_1RG1RA_0LC0RB_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_454_07 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_0RE0LF_1RG1RA_0LC0RB_1RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_454_08 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_0RE0LF_1RG1RA_0LC0RF_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_454_09 : ~halts (TM_from_str "1RB---_0LC1RD_1RA1RD_1RE0RG_0LE0LF_0LC1LF_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_454_10 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0LD_1LB0RG_1RF1LC_0LB1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_454_11 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0LD_1LB0RG_1RF1LD_1LB1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_454_12 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0LD_1LB0RG_1RF1LG_0LB1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_454_13 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0LD_1LB0RG_1RF1RD_0RG1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_454_14 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RB_0RF0RG_1LC1RD_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
