(* SBC7_5727.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5727) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5727_00 : ~halts (TM_from_str "1RB0RE_0LC---_1RG0LD_0LE1LG_1RF1LB_0RG0LA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1LG0RD_0RE1RG_1LF1RB_0LG0RA_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5727_01 : ~halts (TM_from_str "1RB0RE_0LC---_1RG0LD_0LE1LG_1RF1LB_0RG0LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1LG0RD_0RE1RG_1LF1RB_0LG0RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5727_02 : ~halts (TM_from_str "1RB0RE_0LC---_1RG1LD_1LE1RG_0RF0LB_0LC1LB_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1LG1RD_1RE1LG_0LF0RB_0RC1RB_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5727_03 : ~halts (TM_from_str "1RB0RE_0LC---_1RG1LD_1LE1RG_0RF0LB_0LC1LF_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1LG1RD_1RE1LG_0LF0RB_0RC1RF_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5727_04 : ~halts (TM_from_str "1RB0RE_0LC---_1RG1LD_1LE1RG_0RF0LF_0LC1LB_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1LG1RD_1RE1LG_0LF0RF_0RC1RB_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5727_05 : ~halts (TM_from_str "1RB0RE_0LC0LA_---0LD_0LE0RB_1RF1LG_0RG0LA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RA_---0RD_0RE0LB_1LF1RG_0LG0RA_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5727_06 : ~halts (TM_from_str "1RB0RE_0LC0LA_---0LD_0LE0RB_1RF1LG_0RG0LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RA_---0RD_0RE0LB_1LF1RG_0LG0RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5727_07 : ~halts (TM_from_str "1RB0RE_0LC0LA_---1LD_1LE0LG_1RF0LA_1RD0RF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RA_---1RD_1RE0RG_1LF0RA_1LD0LF_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5727_08 : ~halts (TM_from_str "1RB0RE_0LC0LA_1LG0LD_0LE0RA_1RF1LB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RA_1RG0RD_0RE0LA_1LF1RB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5727_09 : ~halts (TM_from_str "1RB0RE_0LC0LA_1RE0RD_0RC---_0LF1RA_1LG1RF_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5727_10 : ~halts (TM_from_str "1RB0RE_0LC0LA_1RE1LD_0LC0RB_0RF1LG_1LB1RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5727_11 : ~halts (TM_from_str "1RB0RE_0LC0LA_1RE1LD_0LC0RB_0RF1LG_1LD1RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5727_12 : ~halts (TM_from_str "1RB0RE_0LC0LB_1LD1RC_1RA0LB_0RF---_1RG0LG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5727_13 : ~halts (TM_from_str "1RB0RE_0LC0LB_1LD1RC_1RA0LB_0RF---_1RG1RB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5727_14 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RD1LB_0RA---_0RF0RA_1RC1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.
