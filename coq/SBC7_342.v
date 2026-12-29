(* SBC7_342.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 342) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_342_00 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RB_1LE1LB_0LF1LB_1LG0LA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LB_1RE1RB_0RF1RB_1RG0RA_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_342_01 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RB_1LE1LB_0LF1LC_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LB_1RE1RB_0RF1RC_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_342_02 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RB_1LE1LB_0LF1RB_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LB_1RE1RB_0RF1LB_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_342_03 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RB_1LE1LB_0LF1RB_0LG1LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LB_1RE1RB_0RF1LB_0RG1RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_342_04 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RB_1LE1LG_0LF0RA_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LB_1RE1RG_0RF0LA_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_342_05 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RB_1LE1RB_0LF0LE_0LG0LA_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LB_1RE1LB_0RF0RE_0RG0RA_1RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_342_06 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RB_1LE1RB_0LF0RA_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LB_1RE1LB_0RF0LA_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_342_07 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RB_1LE1RB_0LF0RA_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LB_1RE1LB_0RF0LA_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_342_08 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RB_1LE1RB_0LF0RF_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LB_1RE1LB_0RF0LF_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_342_09 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RB_1LE1RB_0LF1RB_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LB_1RE1LB_0RF1LB_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_342_10 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RB_1LE1RB_0LF1RB_0LG1LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LB_1RE1LB_0RF1LB_0RG1RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_342_11 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RC_1LE1RB_0LF0LC_1LG0LA_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_342_12 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RC_1LE1RB_0LF0LG_1LG0LA_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_342_13 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RD_1LE0RF_0LF0RF_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LD_1RE0LF_0RF0LF_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_342_14 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RD_1LE0RF_0LF1RB_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LD_1RE0LF_0RF1LB_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.
