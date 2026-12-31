(* SBC7_12398.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12398) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12398_00 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF0LG_1RE0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF0RG_1LE0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12398_01 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF0LG_1RF0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF0RG_1LF0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_12398_02 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF1LF_0LB0LF_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF1RF_0RB0RF_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_12398_03 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF1LF_0LB0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF1RF_0RB0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_12398_04 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF1LF_0LB1LF_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF1RF_0RB1RF_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_12398_05 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF1LF_0LB1LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF1RF_0RB1RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_12398_06 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF1LG_0LB0LF_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF1RG_0RB0RF_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_12398_07 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF1LG_0LB0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF1RG_0RB0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_12398_08 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF1LG_0LB1LF_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF1RG_0RB1RF_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_12398_09 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF1LG_0LB1LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF1RG_0RB1RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_12398_10 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF1LG_0RE0LF_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF1RG_0LE0RF_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_12398_11 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF1LG_0RE0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF1RG_0LE0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_12398_12 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF1LG_0RE1LF_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF1RG_0LE1RF_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_12398_13 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF1LG_0RE1LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF1RG_0LE1RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_12398_14 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF1LG_0RF0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF1RG_0LF0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
