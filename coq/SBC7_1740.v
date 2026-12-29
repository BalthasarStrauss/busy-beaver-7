(* SBC7_1740.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1740) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1740_00 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LG_1RE---_1RF1LF_0RG0RE_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RG_1LE---_1LF1RF_0LG0LE_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1740_01 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LG_1RE---_1RF1LF_0RG0RG_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RG_1LE---_1LF1RF_0LG0LG_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1740_02 : ~halts (TM_from_str "1RB0LC_0LA0LB_1RD1LF_1RE---_0RF0RF_1LB0RG_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1LD1RF_1LE---_0LF0LF_1RB0LG_0RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1740_03 : ~halts (TM_from_str "1RB0LC_0LA0LB_1RD1LF_1RE---_0RF0RG_1LB0RG_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1LD1RF_1LE---_0LF0LG_1RB0LG_0RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1740_04 : ~halts (TM_from_str "1RB0LC_0LA0LB_1RD1LF_1RE---_0RF1RC_1LB0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1LD1RF_1LE---_0LF1LC_1RB0LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1740_05 : ~halts (TM_from_str "1RB0LC_0LA0LB_1RD1LF_1RE---_0RF1RC_1LB0RG_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1LD1RF_1LE---_0LF1LC_1RB0LG_0RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_1740_06 : ~halts (TM_from_str "1RB0LC_0LA0LB_1RD1LF_1RE1LE_0RF0RD_1LB0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1LD1RF_1LE1RE_0LF0LD_1RB0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1740_07 : ~halts (TM_from_str "1RB0LC_0LA0LB_1RD1LF_1RE1LE_0RF0RF_1LB0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1LD1RF_1LE1RE_0LF0LF_1RB0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1740_08 : ~halts (TM_from_str "1RB0LC_0LA0LB_1RD1LF_1RE1LE_0RF0RG_1LB1RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1LD1RF_1LE1RE_0LF0LG_1RB1LD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1740_09 : ~halts (TM_from_str "1RB0LC_0LA0LC_0LD0LG_1RE1LF_0RF0LB_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RC_0RD0RG_1LE1RF_0LF0RB_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1740_10 : ~halts (TM_from_str "1RB0LC_0LA0LC_0LD1LA_1RE---_1RF0RF_1RG1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1740_11 : ~halts (TM_from_str "1RB0LC_0LA0LC_0LD1RG_1LE0RE_0RF0LG_1RD1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RC_0RD1LG_1RE0LE_0LF0RG_1LD1RF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1740_12 : ~halts (TM_from_str "1RB0LC_0LA0LC_1LD0RE_1LE0LG_1RF0LC_1LA0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RC_1RD0LE_1RE0RG_1LF0RC_1RA0LF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1740_13 : ~halts (TM_from_str "1RB0LC_0LA0LC_1LD1LB_0RE1LG_1LC1RF_0RD1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RC_1RD1RB_0LE1RG_1RC1LF_0LD1LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1740_14 : ~halts (TM_from_str "1RB0LC_0LA0LC_1RD1LC_1RE1LB_1RA1RF_0RE0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
