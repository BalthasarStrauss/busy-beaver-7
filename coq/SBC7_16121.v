(* SBC7_16121.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16121) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16121_00 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RA_1LF0RD_0LB---_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LA_1RF0LD_0RB---_1RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16121_01 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RA_1LF0RD_0LB---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LA_1RF0LD_0RB---_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16121_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RB_1LC0LF_0RA---_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LB_1RC0RF_0LA---_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16121_03 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RB_1LC1LF_1LA---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LB_1RC1RF_1RA---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16121_04 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RB_1LC1LF_1RB---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LB_1RC1RF_1LB---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16121_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RB_1LF1LA_1LD---_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LB_1RF1RA_1RD---_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16121_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RD_1LF1LA_0LB---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LD_1RF1RA_0RB---_1RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16121_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RD_1LF1LA_0LB---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LD_1RF1RA_0RB---_1RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16121_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA1RF_1LC0RD_0LB0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA1LF_1RC0LD_0RB0RF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16121_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA1RG_1LF0RD_0LB---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA1LG_1RF0LD_0RB---_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16121_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0RA1RB_0LF1LB_1RB1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0LA1LB_0RF1RB_1LB1RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16121_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RF_0LA---_0LB0RC_0LA0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LF_0RA---_0RB0LC_0RA0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16121_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RF_0LA---_0LB0RC_0LA0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LF_0RA---_0RB0LC_0RA0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16121_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RF_0LA---_0LB0RC_0LA1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LF_0RA---_0RB0LC_0RA1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16121_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RF_0LA---_0LB0RF_0LA0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LF_0RA---_0RB0LF_0RA0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
