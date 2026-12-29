(* SBC7_3089.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3089) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3089_00 : ~halts (TM_from_str "1RB0LE_0LC---_1RE0LD_1LC1LE_0RA1RF_1LD0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3089_01 : ~halts (TM_from_str "1RB0LE_0LC---_1RE0LD_1LC1LE_0RA1RF_1LF0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3089_02 : ~halts (TM_from_str "1RB0LE_0LC---_1RE0LD_1LC1LG_1RF0RE_1RG0RD_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_3089_03 : ~halts (TM_from_str "1RB0LE_0LC---_1RE0LD_1RC1RG_1LF0RG_1LD1LG_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=111111 d1a=11111 *)
Lemma sbc7_3089_04 : ~halts (TM_from_str "1RB0LE_0LC---_1RE0RD_1RC1RF_1LF0RA_1RD0LG_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3089_05 : ~halts (TM_from_str "1RB0LE_0LC---_1RE1LD_0LC0RG_0RF0LD_1RA1RC_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3089_06 : ~halts (TM_from_str "1RB0LE_0LC---_1RE1LD_0RA0RG_0RF0LD_1LB1RC_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3089_07 : ~halts (TM_from_str "1RB0LE_0LC---_1RE1LD_1RA0LC_1LG1RF_1RD0RE_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_3089_08 : ~halts (TM_from_str "1RB0LE_0LC---_1RE1RD_1RC0RA_1LF0RA_1LC0LG_0LF1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_3089_09 : ~halts (TM_from_str "1RB0LE_0LC---_1RE1RD_1RC0RA_1LF1LC_1LC0LG_0LF1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3089_10 : ~halts (TM_from_str "1RB0LE_0LC---_1RF1LD_0RA1RG_1LC0RF_1RD1LF_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_3089_11 : ~halts (TM_from_str "1RB0LE_0LC---_1RF1LD_0RE0LE_0RG1LB_0RG0RE_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3089_12 : ~halts (TM_from_str "1RB0LE_0LC---_1RF1LD_0RE0LE_0RG1LB_0RG0RF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3089_13 : ~halts (TM_from_str "1RB0LE_0LC---_1RF1LD_1RA0LC_1RF1LE_1LE1RG_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3089_14 : ~halts (TM_from_str "1RB0LE_0LC0LA_0LD0LD_1RE1LB_0RF---_1RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
