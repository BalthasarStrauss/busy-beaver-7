(* SBC7_19709.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19709) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19709_00 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RB_1LC0LF_0RA---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LB_1RC0RF_0LA---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19709_01 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RD_1LF0RD_0LB---_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LD_1RF0LD_0RB---_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19709_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RD_1LF0RD_0LB---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LD_1RF0LD_0RB---_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19709_03 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RD_1LF0RD_0RG---_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LD_1RF0LD_0LG---_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19709_04 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RE_1LF1RB_0LB---_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LE_1RF1LB_0RB---_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19709_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RE_1LF1RB_0LB---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LE_1RF1LB_0RB---_1RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19709_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA0RE_1LF1RB_0LB---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA0LE_1RF1LB_0RB---_1RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19709_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA1LA_1LF0RD_0LB---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA1RA_1RF0LD_0RB---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19709_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA1LG_1LF1RB_0RD---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA1RG_1RF1LB_0LD---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19709_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA1RB_1LC0LF_0RG---_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA1LB_1RC0RF_0LG---_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19709_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA1RB_1LF0RD_0LB---_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA1LB_1RF0LD_0RB---_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19709_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA1RB_1LF0RD_0LB---_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA1LB_1RF0LD_0RB---_1LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19709_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA1RB_1LF0RD_0RF1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA1LB_1RF0LD_0LF1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19709_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA1RB_1LF0RD_0RG---_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA1LB_1RF0LD_0LG---_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19709_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RE_0LA1RF_1LC0RD_0LE0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LE_0RA1LF_1RC0LD_0RE0RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
