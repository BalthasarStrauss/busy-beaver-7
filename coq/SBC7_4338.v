(* SBC7_4338.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4338) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4338_00 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LE_0RE0LG_1LF0LB_0LC0RA_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RE_0LE0RG_1RF0RB_0RC0LA_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4338_01 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LE_0RE1LA_1LF0LB_0LC1RA_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RE_0LE1RA_1RF0RB_0RC1LA_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4338_02 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LE_0RE1LG_1LF0LB_0LC0RA_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RE_0LE1RG_1RF0RB_0RC0LA_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4338_03 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LF_1RE0RA_0LC0LC_1RG0LG_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4338_04 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RA_0RE0LF_1LF0LB_0LA0LD_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1LA_0LE0RF_1RF0RB_0RA0RD_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4338_05 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RC_1LE0RC_0RD1LF_1LG1LA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1LC_1RE0LC_0LD1RF_1RG1RA_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4338_06 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RE_0LC0RA_0LF0LD_1RB1LG_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1LE_0RC0LA_0RF0RD_1LB1RG_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4338_07 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RE_0LC0RA_0LF0LD_1RB1LG_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1LE_0RC0LA_0RF0RD_1LB1RG_1RE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_4338_08 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RE_0LE1RF_1RG1LF_0LE0RA_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4338_09 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RE_1RE1LF_0RF0LA_1LG0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1LE_1LE1RF_0LF0RA_1RG0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_4338_10 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RF_0LD1RE_0LF0RA_1RG1LE_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4338_11 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RG_1LE1LE_0LF1LE_1RG0LD_0RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4338_12 : ~halts (TM_from_str "1RB0LG_0RC0LA_0LD0RE_1RE0LG_0RF---_1LC1RB_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4338_13 : ~halts (TM_from_str "1RB0LG_0RC0LA_0LD0RE_1RE0LG_0RF---_1LC1RB_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4338_14 : ~halts (TM_from_str "1RB0LG_0RC0LA_0LD0RG_1LE0RB_1RC0LF_1LE0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
