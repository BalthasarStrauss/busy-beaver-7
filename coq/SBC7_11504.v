(* SBC7_11504.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11504) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11504_00 : ~halts (TM_from_str "1RB1RE_0LC---_1LE1RD_0RE0LA_0LF0RG_1RG0LG_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11504_01 : ~halts (TM_from_str "1RB1RE_0LC---_1LF1LD_1RA0LB_0RD1RG_1RE1LF_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11504_02 : ~halts (TM_from_str "1RB1RE_0LC---_1LF1RD_0RE0LC_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11504_03 : ~halts (TM_from_str "1RB1RE_0LC---_1LG1LD_0RA0RD_0RF0RG_0LC0LB_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11504_04 : ~halts (TM_from_str "1RB1RE_0LC---_1LG1LD_0RA0RD_0RF0RG_0LC0LE_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11504_05 : ~halts (TM_from_str "1RB1RE_0LC---_1LG1LD_0RA0RD_0RF0RG_0LC0LF_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11504_06 : ~halts (TM_from_str "1RB1RE_0LC---_1LG1LD_1LE0RE_0RF1RD_0RA0LB_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11504_07 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1LD_1RF1RG_0RA0RE_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11504_08 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1LD_1RF1RG_0RC0RE_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11504_09 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1LD_1RF1RG_0RC0RE_0RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_11504_10 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1LF_1LD0RG_0RC1RE_1RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_11504_11 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1LG_1LE0RF_1RG1RF_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11504_12 : ~halts (TM_from_str "1RB1RE_0LC---_1RB1RD_0RE0LE_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11504_13 : ~halts (TM_from_str "1RB1RE_0LC---_1RC1LD_0LE1LD_1RF0RG_0RA0RA_0LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=111111 d1a=11 *)
Lemma sbc7_11504_14 : ~halts (TM_from_str "1RB1RE_0LC---_1RC1LD_1RA0LF_1RD1RG_0LC1LC_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;0;1] 15000%N. Qed.
