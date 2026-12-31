(* SBC7_9784.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9784) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_9784_00 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RB_1RD0RE_1LF1RA_0LG1RG_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9784_01 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RB_1RD0RE_1LF1RA_0LG1RG_1RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9784_02 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RD_0LE0RB_1RB1LF_1RA0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LD_0RE0LB_1LB1RF_1LA0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9784_03 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RD_0LE1RG_1RF1LC_0RC0LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LD_0RE1LG_1LF1RC_0LC0RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_9784_04 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RD_1RE1RE_1RG0LA_1LG0LA_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9784_05 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RE_0LE0LB_0LA1RE_1LG0LG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LE_0RE0RB_0RA1LE_1RG0RG_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9784_06 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RE_0RD1LE_0LA0RB_0LG---_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LE_0LD1RE_0RA0LB_0RG---_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9784_07 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RE_0RD1LE_0LA0RE_0LG0LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LE_0LD1RE_0RA0LE_0RG0RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9784_08 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RE_0RD1LE_0LA1LB_0LG0LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LE_0LD1RE_0RA1RB_0RG0RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9784_09 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RE_0RD1LE_0LA1LB_0LG1LD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LE_0LD1RE_0RA1RB_0RG1RD_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9784_10 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RE_0RD1LE_0LA1LB_0LG1RD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LE_0LD1RE_0RA1RB_0RG1LD_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9784_11 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RE_0RD1LE_0LA1LG_0LG0LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LE_0LD1RE_0RA1RG_0RG0RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9784_12 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RE_0RD1LE_0LA1RB_0LG0LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LE_0LD1RE_0RA1LB_0RG0RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9784_13 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RE_0RD1LE_0LA1RB_0LG1LD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LE_0LD1RE_0RA1LB_0RG1RD_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9784_14 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RE_0RD1LE_0LA1RB_0LG1LE_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LE_0LD1RE_0RA1LB_0RG1RE_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
