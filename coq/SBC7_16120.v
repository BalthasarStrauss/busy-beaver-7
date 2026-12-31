(* SBC7_16120.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16120) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16120_00 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RD_0LA1RF_0LB1LD_0LG---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LD_0RA1LF_0RB1RD_0RG---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16120_01 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RD_0LA1RF_0LB1LD_1RB---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LD_0RA1LF_0RB1RD_1LB---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16120_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RD_0LA1RF_0LB1LG_0LF1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LD_0RA1LF_0RB1RG_0RF1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16120_03 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RD_0LA1RF_0LB1LG_0LG---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LD_0RA1LF_0RB1RG_0RG---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16120_04 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RD_0LA1RF_0LB1RG_0LC---_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LD_0RA1LF_0RB1LG_0RC---_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16120_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RD_0LA1RF_1LD0RD_0LC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LD_0RA1LF_1RD0LD_0RC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16120_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RD_0LA1RF_1LD0RD_0LE0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LD_0RA1LF_1RD0LD_0RE0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16120_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RD_0LA1RF_1LD1LB_0LC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LD_0RA1LF_1RD1RB_0RC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16120_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RD_0LA1RF_1LD1LB_0LC1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LD_0RA1LF_1RD1RB_0RC1LE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16120_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RD_0LA1RF_1RD1LB_0LE---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LD_0RA1LF_1LD1RB_0RE---_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16120_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RD_1LA0RF_1RF1LB_0LA1LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LD_1RA0LF_1LF1RB_0RA1RF_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16120_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RA_1LF0RD_0LB---_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LA_1RF0LD_0RB---_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16120_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RA_1LF0RD_0LB---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LA_1RF0LD_0RB---_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16120_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RA_1LF0RD_0LB---_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LA_1RF0LD_0RB---_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16120_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RA_1LF0RD_0LB---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LA_1RF0LD_0RB---_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
