(* SBC7_14089.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14089) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14089_00 : ~halts (TM_from_str "1RB0LE_1RC1LF_0LD0RA_0RB1RE_1LA1RD_0LA1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14089_01 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1LE0RE_0LB0RE_0LG0LC_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD---_1RE0LE_0RB0LE_0RG0RC_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14089_02 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1LE0RE_0LB1RC_0LG1LE_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD---_1RE0LE_0RB1LC_0RG1RE_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14089_03 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1LE0RE_0LB1RG_1LE0LC_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD---_1RE0LE_0RB1LG_1RE0RC_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14089_04 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1LE0RE_0LB1RG_1LE1LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD---_1RE0LE_0RB1LG_1RE1RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14089_05 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0LE_1LE1LB_0LB0RB_0LC1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0RE_1RE1RB_0RB0LB_0RC1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14089_06 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0LE_1LE1LG_0LB0RB_0LC1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0RE_1RE1RG_0RB0LB_0RC1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14089_07 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LB_1LE0LG_0LB0RE_0LA1LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RB_1RE0RG_0RB0LE_0RA1RD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14089_08 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LB_1LE1LG_0LB0RE_0LA1LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RB_1RE1RG_0RB0LE_0RA1RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14089_09 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LG_1LE0RE_0LB0RE_0LC0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RG_1RE0LE_0RB0LE_0RC0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14089_10 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LG_1LE0RE_0LB0RE_0LC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RG_1RE0LE_0RB0LE_0RC0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14089_11 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LG_1LE0RE_0LB0RE_0LC1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RG_1RE0LE_0RB0LE_0RC1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14089_12 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LG_1LE0RE_0LB1LA_0LC0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RG_1RE0LE_0RB1RA_0RC0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14089_13 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LG_1LE0RE_0LB1LC_0LA0RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RG_1RE0LE_0RB1RC_0RA0LD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14089_14 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LG_1LE0RE_0LB1LC_0LC0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RG_1RE0LE_0RB1RC_0RC0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
