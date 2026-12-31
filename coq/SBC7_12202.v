(* SBC7_12202.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12202) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12202_00 : ~halts (TM_from_str "1RB1RG_0LC---_1RF1LD_0LE0LG_1LC1RG_0RA0RF_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12202_01 : ~halts (TM_from_str "1RB1RG_0LC---_1RF1LD_1LE0RE_0LC1RF_0LA0LG_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LF1RD_1RE0LE_0RC1LF_0RA0RG_0LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12202_02 : ~halts (TM_from_str "1RB1RG_0LC---_1RF1LD_1LE0RE_0LC1RF_0RD0LA_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LF1RD_1RE0LE_0RC1LF_0LD0RA_0RG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12202_03 : ~halts (TM_from_str "1RB1RG_0LC---_1RF1LD_1LE0RE_0LC1RG_0LA0LB_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LF1RD_1RE0LE_0RC1LG_0RA0RB_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12202_04 : ~halts (TM_from_str "1RB1RG_0LC---_1RF1RD_1LC1LE_0RA0LD_1LE0RF_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12202_05 : ~halts (TM_from_str "1RB1RG_0LC---_1RG1LD_0LE0RA_0RF0LB_1LB1LC_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LG1RD_0RE0LA_0LF0RB_1RB1RC_0LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12202_06 : ~halts (TM_from_str "1RB1RG_0LC---_1RG1LD_0LE0RA_0RF0LB_1LB1RG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LG1RD_0RE0LA_0LF0RB_1RB1LG_0LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12202_07 : ~halts (TM_from_str "1RB1RG_0LC---_1RG1LD_0LE1LC_0RF0LB_1LB0RA_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LG1RD_0RE1RC_0LF0RB_1RB0LA_0LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12202_08 : ~halts (TM_from_str "1RB1RG_0LC---_1RG1LD_0LE1RG_0RF0LB_1LB0RA_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LG1RD_0RE1LG_0LF0RB_1RB0LA_0LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12202_09 : ~halts (TM_from_str "1RB1RG_0LC0LA_---0LD_1LE0RE_0RF0LG_1RD1LF_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RA_---0RD_1RE0LE_0LF0RG_1LD1RF_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_12202_10 : ~halts (TM_from_str "1RB1RG_0LC0LA_0LD0LD_1RE1LB_0RF---_1RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_12202_11 : ~halts (TM_from_str "1RB1RG_0LC0LA_0LD0RB_1RE1LB_0RF---_1RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_12202_12 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RE0LD_1RC0RG_1RF0RC_1LB1RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12202_13 : ~halts (TM_from_str "1RB1RG_0LC0LA_1RE1LD_0LB0RB_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12202_14 : ~halts (TM_from_str "1RB1RG_0LC0LA_1RE1LD_0LB0RB_0RF---_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
