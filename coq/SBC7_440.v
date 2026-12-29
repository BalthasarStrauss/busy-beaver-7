(* SBC7_440.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 440) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=100100 d1a=1 *)
Lemma sbc7_440_00 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LF_1RE1LB_1LC1RA_0LG0RC_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_440_01 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LG_0RE1LF_1LA0LC_1LG0RE_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_0LD0RG_0LE1RF_1RA0RC_1RG0LE_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_440_02 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0RA_1RE0LG_1RF1LD_1RG0RF_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_440_03 : ~halts (TM_from_str "1RB---_0RC0RF_0RD1LC_1RE0LF_1LC1RA_0LG0RB_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_440_04 : ~halts (TM_from_str "1RB---_0RC0RF_0RD1LC_1RE0LF_1LC1RA_0LG0RC_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_440_05 : ~halts (TM_from_str "1RB---_0RC0RF_0RD1RB_0LE1LD_1RF0LG_1LC0RA_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_440_06 : ~halts (TM_from_str "1RB---_0RC0RF_0RD1RB_0LE1LD_1RF0LG_1LC0RA_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_440_07 : ~halts (TM_from_str "1RB---_0RC0RF_0RD1RF_1LE1RB_0LF0RA_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_0LD1LF_1RE1LB_0RF0LA_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_440_08 : ~halts (TM_from_str "1RB---_0RC0RF_1LB0LD_1LE1RA_1RF0LC_1RG0RE_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_440_09 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LB_0LE0RB_1RA0LC_0RG1RE_1LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_440_10 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LB_0LE0RB_1RA0LC_1RG1RE_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_440_11 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LB_1RE0LG_1LA1LF_1LG1RB_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RB_1LE0RG_1RA1RF_1RG1LB_1RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_440_12 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LC_0LE1LD_1RF1RB_1RG0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_440_13 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LE_0LE0LA_0RA1LF_0LG1LD_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RE_0RE0RA_0LA1RF_0RG1RD_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_440_14 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RC_1LE0LF_0LD1RD_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LC_1RE0RF_0RD1LD_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] [1;1] [0] 15000%N. Qed.
