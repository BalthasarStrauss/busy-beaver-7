(* SBC7_3936.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3936) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3936_00 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD---_0LB0RG_1RA1RD_0LE1LF_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3936_01 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RA_0RB---_1LF1RE_1LG1LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LA_0LB---_1RF1LE_1RG1RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3936_02 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RD_1LE---_0RB0RF_1LG1RG_0LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3936_03 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RD_1RE---_0RB0RF_1LG1RG_0LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_3936_04 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RG_1LB1LE_0LD0LA_1LE---_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LG_1RB1RE_0RD0RA_1RE---_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_3936_05 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RG_1LB1LE_0LD0LA_1LE---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LG_1RB1RE_0RD0RA_1RE---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_3936_06 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RG_1LB1LE_0LD0LA_1LE---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LG_1RB1RE_0RD0RA_1RE---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3936_07 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RG_1LB1LE_0LD0LA_1LE---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LG_1RB1RE_0RD0RA_1RE---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3936_08 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RG_1LB1LE_0LD0LA_1LE---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LG_1RB1RE_0RD0RA_1RE---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3936_09 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RG_1LB1LE_0LD0LA_1LE---_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LG_1RB1RE_0RD0RA_1RE---_1LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_3936_10 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RG_1LB1LE_0LD0LA_1RE---_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LG_1RB1RE_0RD0RA_1LE---_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_3936_11 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RG_1LB1LE_0LD0LA_1RE---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LG_1RB1RE_0RD0RA_1LE---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_3936_12 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RG_1LB1LE_0LD0LA_1RE---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LG_1RB1RE_0RD0RA_1LE---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3936_13 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RG_1LB1LE_0LD0LA_1RE---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LG_1RB1RE_0RD0RA_1LE---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3936_14 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RG_1LB1LE_0LD0LA_1RE---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LG_1RB1RE_0RD0RA_1LE---_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
