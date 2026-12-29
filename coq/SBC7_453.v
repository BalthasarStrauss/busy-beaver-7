(* SBC7_453.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 453) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_453_00 : ~halts (TM_from_str "1RB---_0LC1LD_1RD1LB_0RE1LB_0LF1RF_0RG0RA_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_453_01 : ~halts (TM_from_str "1RB---_0LC1LD_1RD1LB_0RE1LB_0LG1RF_0RG0RA_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_453_02 : ~halts (TM_from_str "1RB---_0LC1LD_1RD1LB_0RE1LB_1LA1RF_0RG0RA_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_453_03 : ~halts (TM_from_str "1RB---_0LC1LD_1RD1LB_0RE1LB_1LA1RF_0RG0RA_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_453_04 : ~halts (TM_from_str "1RB---_0LC1LD_1RD1LB_0RE1LB_1LA1RF_0RG0RA_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_453_05 : ~halts (TM_from_str "1RB---_0LC1LE_1RA0LD_1RE1LB_0RF0LC_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_453_06 : ~halts (TM_from_str "1RB---_0LC1LE_1RF1RD_1LE0RG_1LC0LB_1RD1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_453_07 : ~halts (TM_from_str "1RB---_0LC1LF_1RA1RD_1RE1RB_1LD1RG_1RC0LB_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_453_08 : ~halts (TM_from_str "1RB---_0LC1LF_1RA1RD_1RE1RB_1LD1RG_1RD0LB_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_453_09 : ~halts (TM_from_str "1RB---_0LC1LF_1RF0RD_0LE1RG_1LB0RF_0RD1LB_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_453_10 : ~halts (TM_from_str "1RB---_0LC1LG_1LE0LD_1RA1LC_1RF1RE_0RG1RF_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_453_11 : ~halts (TM_from_str "1RB---_0LC1RA_1RF0LD_0RE1RB_1LB0RF_0RG1RD_1LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=110 d1=111 d1a=111 *)
Lemma sbc7_453_12 : ~halts (TM_from_str "1RB---_0LC1RC_0LF1LD_0LE1RG_0RA0RB_1RD1LF_0RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 1%nat F E B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] [1;1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_453_13 : ~halts (TM_from_str "1RB---_0LC1RC_0RF0LD_0LE0LC_1LA1LC_1RG0RC_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_453_14 : ~halts (TM_from_str "1RB---_0LC1RC_1RE0LD_1LA1LF_1RF1RC_1LC0RG_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
