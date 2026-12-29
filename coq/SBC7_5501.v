(* SBC7_5501.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5501) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5501_00 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1LE1LF_0RF1RD_1LB1RG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1RE1RF_0LF1LD_1RB1LG_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5501_01 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1LE1LF_0RF1RG_1LB1LG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1RE1RF_0LF1LG_1RB1RG_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5501_02 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1LE1LF_0RF1RG_1LB1RG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1RE1RF_0LF1LG_1RB1LG_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5501_03 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1RE1LF_0RF0LA_1LG1LD_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1LE1RF_0LF0RA_1RG1RD_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5501_04 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1RE1LF_0RF0LA_1LG1RE_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1LE1RF_0LF0RA_1RG1LE_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5501_05 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1RE1LG_0RF0LA_0RG0LE_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1LE1RG_0LF0RA_0LG0RE_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5501_06 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1RE1LG_0RF0LA_0RG0RG_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1LE1RG_0LF0RA_0LG0LG_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5501_07 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1RE1LG_0RF0LA_0RG0RG_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1LE1RG_0LF0RA_0LG0LG_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5501_08 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1RE1LG_0RF0LA_0RG1LD_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1LE1RG_0LF0RA_0LG1RD_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5501_09 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1RE1LG_0RF0LA_0RG1LF_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1LE1RG_0LF0RA_0LG1RF_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5501_10 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1RE1LG_0RF0LA_0RG1RE_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1LE1RG_0LF0RA_0LG1LE_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5501_11 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1RE1LG_0RF0LA_0RG1RE_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1LE1RG_0LF0RA_0LG1LE_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_5501_12 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1RE1LG_0RF0LA_1LE0RG_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1LE1RG_0LF0RA_1RE0LG_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5501_13 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0LB_1RE1LG_0RF0LA_1LE0RG_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0RB_1LE1RG_0LF0RA_1RE0LG_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5501_14 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0RB_1RE1LG_0RF0LA_1LC1LD_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0LB_1LE1RG_0LF0RA_1RC1RD_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
