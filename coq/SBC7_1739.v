(* SBC7_1739.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1739) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1739_00 : ~halts (TM_from_str "1RB0LC_0LA0LA_1RD0LG_0RE---_0RF0RD_1LB1RC_1RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1739_01 : ~halts (TM_from_str "1RB0LC_0LA0LA_1RD0LG_0RE---_0RF0RD_1LB1RC_1RF1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_1739_02 : ~halts (TM_from_str "1RB0LC_0LA0LA_1RD0LG_0RE---_0RF0RD_1LB1RC_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1739_03 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LE_0RE---_1LB1RF_1RG1LG_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RE_0LE---_1RB1LF_1LG1RG_0LE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1739_04 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LE_0RE---_1LB1RF_1RG1LG_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RE_0LE---_1RB1LF_1LG1RG_0LE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1739_05 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LE_0RE0RE_1LB1RF_1RD0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RE_0LE0LE_1RB1LF_1LD0LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1739_06 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LE_0RE0RE_1LB1RF_1RD0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RE_0LE0LE_1RB1LF_1LD0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1739_07 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LE_0RE0RF_1LB1RF_1RD0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RE_0LE0LF_1RB1LF_1LD0LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1739_08 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LE_0RE0RG_1LB1RF_1RD0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RE_0LE0LG_1RB1LF_1LD0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1739_09 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LE_0RE0RG_1LB1RF_1RD1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RE_0LE0LG_1RB1LF_1LD1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1739_10 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LE_1RC---_1LB1RF_1RG1LG_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RE_1LC---_1RB1LF_1LG1RG_0LE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1739_11 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LE_1RC---_1LB1RF_1RG1LG_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RE_1LC---_1RB1LF_1LG1RG_0LE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1739_12 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LF_1LE---_0RF0RF_1LB1RG_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RF_1RE---_0LF0LF_1RB1LG_1LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1739_13 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LF_1LE---_0RF0RG_1LB1RG_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RF_1RE---_0LF0LG_1RB1LG_1LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1739_14 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LG_0RE---_1RF1LF_0RG0RG_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RG_0LE---_1LF1RF_0LG0LG_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
