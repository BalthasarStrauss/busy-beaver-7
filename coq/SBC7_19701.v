(* SBC7_19701.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19701) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19701_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA---_1LF1RB_0LG0RA_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA---_1RF1LB_0RG0LA_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19701_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA---_1LF1RG_0LB---_0RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA---_1RF1LG_0RB---_0LC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19701_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA0LG_1LF0RD_0LB---_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA0RG_1RF0LD_0RB---_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19701_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA0RA_1LF1RG_0LB---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA0LA_1RF1LG_0RB---_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19701_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA0RB_1LC1LA_0LG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA0LB_1RC1RA_0RG0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19701_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA0RD_1LF1LG_0LB---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA0LD_1RF1RG_0RB---_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19701_06 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA0RG_1LF0RD_0LB---_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA0LG_1RF0LD_0RB---_0LG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19701_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA0RG_1LF0RD_0LB1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA0LG_1RF0LD_0RB1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19701_08 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA1RA_1LF0RD_0LB0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA1LA_1RF0LD_0RB0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19701_09 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA1RB_1LC0RD_0LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA1LB_1RC0LD_0RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19701_10 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA1RB_1LC0RD_0LG0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA1LB_1RC0LD_0RG0RF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19701_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA1RB_1LF1LA_0LB0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA1LB_1RF1RA_0RB0LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19701_12 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA1RB_1LF1LG_0LB---_0RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA1LB_1RF1RG_0RB---_0LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19701_13 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA1RG_1LC1RB_---1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA1LG_1RC1LB_---1LE_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19701_14 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RE_0LA1RG_1LF0RD_0LB---_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LE_0RA1LG_1RF0LD_0RB---_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
