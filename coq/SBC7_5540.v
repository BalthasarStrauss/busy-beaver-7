(* SBC7_5540.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5540) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5540_00 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD1LB_0RE0LA_1RA1RF_0RA0RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5540_01 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD1LB_0RE1LB_1LA1LF_0RB---_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5540_02 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RE0LD_0RB1LE_1LF0RA_---0LG_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5540_03 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RE1LD_1LB0LF_0RD1LA_0RC---_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1LE1RD_1RB0RF_0LD1RA_0LC---_0RG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5540_04 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RE1LD_1LB1RF_0LD0LB_0RD1LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1LE1RD_1RB1LF_0RD0RB_0LD1RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5540_05 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RE1LD_1LB1RF_0RD0LB_0RD1LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1LE1RD_1RB1LF_0LD0RB_0LD1RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_5540_06 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RF0LD_1RE0LC_0RF0LA_1LE0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5540_07 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RF0RD_0LE0RF_1LB1RC_0RE1LA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011000 d1a=01 *)
Lemma sbc7_5540_08 : ~halts (TM_from_str "1RB0RD_0RC---_0LD0RA_1RE1LC_1LE0LF_1RB0LG_1RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_0RD0LA_1LE1RC_1RE0RF_1LB0RG_1LC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;0;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011000 d1a=01 *)
Lemma sbc7_5540_09 : ~halts (TM_from_str "1RB0RD_0RC---_0LD0RA_1RE1LC_1LE0LF_1RB0LG_1RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_0RD0LA_1LE1RC_1RE0RF_1LB0RG_1LC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;0;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5540_10 : ~halts (TM_from_str "1RB0RD_0RC---_0LD0RE_1RE0RC_1RF1RA_1LG0LF_1RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5540_11 : ~halts (TM_from_str "1RB0RD_0RC---_1LB1RD_1LE1RA_1RG0LF_0LE1LE_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5540_12 : ~halts (TM_from_str "1RB0RD_0RC---_1LD0LE_1RC1RG_1RF1LE_1RD1LC_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5540_13 : ~halts (TM_from_str "1RB0RD_0RC---_1LD0RD_0LE1RF_1RB1LC_0RA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RD0LD_0RE1LF_1LB1RC_0LA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5540_14 : ~halts (TM_from_str "1RB0RD_0RC---_1LD0RD_0LE1RG_0RF1LC_0LA0LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RD0LD_0RE1LG_0LF1RC_0RA0RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
