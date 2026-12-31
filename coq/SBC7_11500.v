(* SBC7_11500.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11500) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11500_00 : ~halts (TM_from_str "1RB1RE_0LB1RC_0RD0RF_1LD0RA_1LF0LA_1RG0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11500_01 : ~halts (TM_from_str "1RB1RE_0LB1RC_0RD0RG_1LD0RA_1LF0LA_1RD0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11500_02 : ~halts (TM_from_str "1RB1RE_0LB1RC_0RD1RF_1LD0RA_1LF0LA_1RG0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11500_03 : ~halts (TM_from_str "1RB1RE_0LB1RC_0RD1RG_1LD0RA_1LF0LA_1RD0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11500_04 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD0RG_1RF1LE_0LC0RD_1RA0RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11500_05 : ~halts (TM_from_str "1RB1RE_0LC---_---1RD_0RE0LE_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=100 d1a=- *)
Lemma sbc7_11500_06 : ~halts (TM_from_str "1RB1RE_0LC---_0LA1LD_1LE1LG_1RF0LD_1RA0RE_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RA1RD_1RE1RG_1LF0RD_1LA0LE_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11500_07 : ~halts (TM_from_str "1RB1RE_0LC---_0LA1LD_1RA0LC_1RF1LE_1LE1RG_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11500_08 : ~halts (TM_from_str "1RB1RE_0LC---_0LA1LD_1RA0LF_1RF1LE_1LC1RG_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11500_09 : ~halts (TM_from_str "1RB1RE_0LC---_0LD0LB_1RE1LG_0RF1LE_0RG0RA_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RD0RB_1LE1RG_0LF1RE_0LG0LA_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_11500_10 : ~halts (TM_from_str "1RB1RE_0LC---_0LD0LB_1RE1LG_0RF1LF_0RG0RA_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RD0RB_1LE1RG_0LF1RF_0LG0LA_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11500_11 : ~halts (TM_from_str "1RB1RE_0LC---_0LD0LB_1RE1LG_0RF1LF_0RG0RA_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RD0RB_1LE1RG_0LF1RF_0LG0LA_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_11500_12 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LB_1RE1LG_0RF0LG_0RA0LB_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RD1RB_1LE1RG_0LF0RG_0LA0RB_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_11500_13 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LB_1RE1LG_0RF1LG_0RA0LB_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RD1RB_1LE1RG_0LF1RG_0LA0RB_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_11500_14 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LB_1RE1LG_0RF1LG_0RA0LB_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RD1RB_1LE1RG_0LF1RG_0LA0RB_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.
