(* SBC7_9014.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9014) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9014_00 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA---_0LF0RG_0RC0LD_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA---_0RF0LG_0LC0RD_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9014_01 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA---_0LF0RG_0RC0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA---_0RF0LG_0LC0RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9014_02 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA---_0LF0RG_0RC0LD_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA---_0RF0LG_0LC0RD_1LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9014_03 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA1LC_0LF0RA_1RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA1RC_0RF0LA_1LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9014_04 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0RA---_0LF0RA_1RB1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0LA---_0RF0LA_1LB1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9014_05 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0RA---_0LF0RF_1RB1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0LA---_0RF0LF_1LB1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9014_06 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LF_0LA0RB_0LA1RG_0RE---_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9014_07 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LF_0RA---_0LF0RA_1RB1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RF_0LA---_0RF0LA_1LB1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9014_08 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LF_0RA---_0LF0RF_1RB1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RF_0LA---_0RF0LF_1LB1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9014_09 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LG_0LA---_0LF0RG_0RC0LD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RG_0RA---_0RF0LG_0LC0RD_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9014_10 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LG_0LA---_0LF0RG_0RC0LD_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RG_0RA---_0RF0LG_0LC0RD_1LB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9014_11 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LG_0LA---_0LF0RG_0RC0LD_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RG_0RA---_0RF0LG_0LC0RD_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9014_12 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LG_0LA---_0LF0RG_0RC0LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RG_0RA---_0RF0LG_0LC0RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9014_13 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LG_0LA---_0LF0RG_0RC0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RG_0RA---_0RF0LG_0LC0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9014_14 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LG_0LA---_0LF0RG_0RC0LD_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RG_0RA---_0RF0LG_0LC0RD_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
