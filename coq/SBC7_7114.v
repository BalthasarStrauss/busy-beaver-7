(* SBC7_7114.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7114) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7114_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF1LA_0RA0LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF1RA_0LA0RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7114_01 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF1LA_0RA0LB_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF1RA_0LA0RB_0LC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7114_02 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF1LA_0RA0LB_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF1RA_0LA0RB_0LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7114_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF1LA_0RA0LB_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF1RA_0LA0RB_0LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7114_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF1LF_0RA0LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF1RF_0LA0RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7114_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF1LF_0RA0LB_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF1RF_0LA0RB_0LC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7114_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF1LF_0RA0LB_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF1RF_0LA0RB_0LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7114_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1LF1LF_0RA0LB_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1RF1RF_0LA0RB_0LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7114_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1RD1LF_0RA0LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1LD1RF_0LA0RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7114_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1RD1LF_0RA0LB_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1LD1RF_0LA0RB_0LC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7114_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1RD1LF_0RA0LB_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1LD1RF_0LA0RB_0LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7114_11 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE---_1RD1LF_0RA0LB_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_0RE---_1LD1RF_0LA0RB_0LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7114_12 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_1LE1LA_0RA0LC_1RE---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_1RE1RA_0LA0RC_1LE---_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7114_13 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_1LE1LA_0RA0LC_1RE---_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_1RE1RA_0LA0RC_1LE---_0LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7114_14 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_1LE1LA_0RA0LC_1RE---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RG0RD_1RE1RA_0LA0RC_1LE---_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
