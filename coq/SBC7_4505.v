(* SBC7_4505.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4505) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4505_00 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC---_0LF0RD_0RG0RF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC---_0RF0LD_0LG0LF_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4505_01 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC---_0LF1LA_0RG0RF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC---_0RF1RA_0LG0LF_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4505_02 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC---_1LB1LF_1RB0RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC---_1RB1RF_1LB0LF_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4505_03 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC---_1LB1LF_1RB0RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC---_1RB1RF_1LB0LF_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4505_04 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC---_1LB1LF_1RB0RF_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC---_1RB1RF_1LB0LF_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4505_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC---_1LB1LF_1RB0RF_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC---_1RB1RF_1LB0LF_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4505_06 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC---_1LF0LB_1RB0RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC---_1RF0RB_1LB0LF_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4505_07 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC---_1LF0LB_1RB0RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC---_1RF0RB_1LB0LF_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4505_08 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC---_1LF0LB_1RB0RF_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC---_1RF0RB_1LB0LF_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4505_09 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC---_1LF0LB_1RB0RF_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC---_1RF0RB_1LB0LF_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4505_10 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC---_1LF1LF_1RB0RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC---_1RF1RF_1LB0LF_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4505_11 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC---_1LF1LF_1RB0RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC---_1RF1RF_1LB0LF_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4505_12 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC---_1LF1LG_1RB0RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC---_1RF1RG_1LB0LF_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4505_13 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC0LC_0LE0RF_0RG---_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC0RC_0RE0LF_0LG---_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4505_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC0LC_0LE0RF_0RG---_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC0RC_0RE0LF_0LG---_1LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
