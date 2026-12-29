(* SBC7_7072.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7072) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7072_00 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB1RG_1LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB1LG_1RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7072_01 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LG0RD_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RG0LD_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7072_02 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LG0RD_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RG0LD_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_7072_03 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LG0RD_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RG0LD_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7072_04 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LG1RD_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RG1LD_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7072_05 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LG1RD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RG1LD_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7072_06 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LG1RD_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RG1LD_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7072_07 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LG1RD_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RG1LD_1RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_7072_08 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LG1RD_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RG1LD_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_7072_09 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_1RG0RD_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_1LG0LD_0RG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7072_10 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_1RG1RD_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_1LG1LD_0RG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7072_11 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LG_0LB0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RG_0RB0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7072_12 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LG_0LB0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RG_0RB0LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7072_13 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LG_0LB0RD_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RG_0RB0LD_0LG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7072_14 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LG_0LB1RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RG_0RB1LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
