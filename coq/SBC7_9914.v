(* SBC7_9914.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9914) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9914_00 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RA_0RE0RG_---1LF_0LA1RD_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9914_01 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_0RB---_0LA0LD_0LG0LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_0LB---_0RA0RD_0RG0RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9914_02 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_0RB---_0LA0LD_0LG0LD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_0LB---_0RA0RD_0RG0RD_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9914_03 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_0RB---_0LA0LD_0LG0RC_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_0LB---_0RA0RD_0RG0LC_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9914_04 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_0RB---_0LA0LD_0LG1LD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_0LB---_0RA0RD_0RG1RD_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9914_05 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_0RB---_0LA0LD_0LG1LE_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_0LB---_0RA0RD_0RG1RE_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9914_06 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_0RB---_0LA0LD_0LG1LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_0LB---_0RA0RD_0RG1RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9914_07 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_0RB---_0LA0RC_0LG1LD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_0LB---_0RA0LC_0RG1RD_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9914_08 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_0RB---_0LA0RF_0LG0RB_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_0LB---_0RA0LF_0RG0LB_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9914_09 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_0RB---_0LA1RA_0LG0LD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_0LB---_0RA1LA_0RG0RD_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9914_10 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_0RB0LE_0LA0LD_1LG---_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_0LB0RE_0RA0RD_1RG---_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9914_11 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_0RB0RB_0LA0RD_0LG---_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_0LB0LB_0RA0LD_0RG---_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9914_12 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_0RB1LC_0LA0RC_0LG---_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_0LB1RC_0RA0LC_0RG---_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_9914_13 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_0RB1LG_0LA1RE_1LD0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_0LB1RG_0RA1LE_1RD0RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9914_14 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RD_0RE1LA_1RC0LD_0LE0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LD_0LE1RA_1LC0RD_0RE0RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.
