(* SBC7_6101.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6101) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_6101_00 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD1RG_1LF1LE_1RA0LF_1RA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1LC_1RD1LG_1RF1RE_1LA0RF_1LA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6101_01 : ~halts (TM_from_str "1RB0RF_0LB1RC_1RD0RA_1LE0LE_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6101_02 : ~halts (TM_from_str "1RB0RF_0LC---_0LC0LD_1RE1LD_1RF1LC_1RC1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6101_03 : ~halts (TM_from_str "1RB0RF_0LC---_0LD0LB_1LE1LF_0RF0LG_1LB1RG_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RD0RB_1RE1RF_0LF0RG_1RB1LG_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6101_04 : ~halts (TM_from_str "1RB0RF_0LC---_0LD0LB_1LE1LF_0RF0RF_1LB1RG_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RD0RB_1RE1RF_0LF0LF_1RB1LG_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6101_05 : ~halts (TM_from_str "1RB0RF_0LC---_0LD0LB_1LE1LF_0RF1LE_1LB1RG_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RD0RB_1RE1RF_0LF1RE_1RB1LG_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6101_06 : ~halts (TM_from_str "1RB0RF_0LC---_0LD0LB_1LE1LF_0RF1RD_1LB1RG_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RD0RB_1RE1RF_0LF1LD_1RB1LG_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6101_07 : ~halts (TM_from_str "1RB0RF_0LC---_0LD0LB_1LE1LF_0RF1RG_1LB1LG_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RD0RB_1RE1RF_0LF1LG_1RB1RG_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6101_08 : ~halts (TM_from_str "1RB0RF_0LC---_0LD0LB_1LE1LF_0RF1RG_1LB1RG_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RD0RB_1RE1RF_0LF1LG_1RB1LG_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6101_09 : ~halts (TM_from_str "1RB0RF_0LC---_0LD0LB_1RE1LF_0RF1LA_1LG1RE_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RD0RB_1LE1RF_0LF1RA_1RG1LE_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6101_10 : ~halts (TM_from_str "1RB0RF_0LC---_0LD0LB_1RE1LG_0RF1LA_0RG1LF_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RD0RB_1LE1RG_0LF1RA_0LG1RF_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6101_11 : ~halts (TM_from_str "1RB0RF_0LC---_0LD0LB_1RE1LG_0RF1LA_0RG1RE_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RD0RB_1LE1RG_0LF1RA_0LG1LE_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6101_12 : ~halts (TM_from_str "1RB0RF_0LC---_0LD0LB_1RE1LG_0RF1LA_0RG1RE_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RD0RB_1LE1RG_0LF1RA_0LG1LE_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6101_13 : ~halts (TM_from_str "1RB0RF_0LC---_0LD0LB_1RE1LG_0RF1LA_0RG1RE_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RD0RB_1LE1RG_0LF1RA_0LG1LE_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6101_14 : ~halts (TM_from_str "1RB0RF_0LC---_0LD0LD_1LE1RG_1RA1LC_1RD0RF_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
