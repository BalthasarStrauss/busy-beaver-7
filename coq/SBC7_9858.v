(* SBC7_9858.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9858) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9858_00 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RE_0RD1LE_0LA0RE_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LE_0LD1RE_0RA0LE_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9858_01 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RE_0RD1LE_0LA0RE_0LB1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LE_0LD1RE_0RA0LE_0RB1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9858_02 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RE_0RD1LE_0LA0RE_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LE_0LD1RE_0RA0LE_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9858_03 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RE_0RD1LE_0LA0RG_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LE_0LD1RE_0RA0LG_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9858_04 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RE_0RD1LE_0LA0RG_0LB1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LE_0LD1RE_0RA0LG_0RB1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9858_05 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RE_0RD1LE_0LA0RG_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LE_0LD1RE_0RA0LG_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9858_06 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RE_0RD1LE_0LA1LB_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LE_0LD1RE_0RA1RB_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9858_07 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RE_0RD1LE_0LA1LB_0LB1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LE_0LD1RE_0RA1RB_0RB1LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9858_08 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RE_0RD1LE_0LA1RB_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LE_0LD1RE_0RA1LB_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9858_09 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RE_0RD1LE_0LA1RB_0LB1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LE_0LD1RE_0RA1LB_0RB1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9858_10 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RE_0RD1LE_0LA1RB_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LE_0LD1RE_0RA1LB_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9858_11 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RG_0LE---_0RG1LF_0LB1LD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LG_0RE---_0LG1RF_0RB1RD_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9858_12 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RG_0LE---_0RG1LF_0LB1LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LG_0RE---_0LG1RF_0RB1RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9858_13 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RG_0LE---_0RG1LF_0LB1LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LG_0RE---_0LG1RF_0RB1RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9858_14 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RG_0LE---_0RG1LF_0LB1LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LG_0RE---_0LG1RF_0RB1RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
