(* SBC7_14297.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14297) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14297_00 : ~halts (TM_from_str "1RB0LF_1RC1LD_1LD1LA_0LE0RD_1RF1LB_0RC0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_1RD1RA_0RE0LD_1LF1RB_0LC0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14297_01 : ~halts (TM_from_str "1RB0LF_1RC1LE_0LD0LA_0RE1RD_1LF0RF_0LB0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_0RD0RA_0LE1LD_1RF0LF_0RB0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14297_02 : ~halts (TM_from_str "1RB0LF_1RC1LE_0LD0RG_1LA1LB_1RA0RD_0LD1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_0RD0LG_1RA1RB_1LA0LD_0RD1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14297_03 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD---_1LE1RF_0LF1RA_0RG1RG_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14297_04 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RB_1LE0RF_0LA0RG_0RE1LA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E C [1] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14297_05 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RB_1LE0RF_0LA1RG_0RE1LA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E C [1] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14297_06 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0LG_1LF1LB_0LC1RE_0RG---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0RG_1RF1RB_0RC1LE_0LG---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011110 d1=011010 d1a=01 *)
Lemma sbc7_14297_07 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RG_0LA0LB_0RA0LG_1LC---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0LG_0RA0RB_0LA0RG_1RC---_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E B [1] [1] [0;0;1] [1] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14297_08 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1LE_0LE0LB_0LA0RE_0LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1RE_0RE0RB_0RA0LE_0RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14297_09 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1LE_0LE0LB_0LA0RE_0LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1RE_0RE0RB_0RA0LE_0RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14297_10 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1LE_0LE0LB_0LA0RE_0LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1RE_0RE0RB_0RA0LE_0RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14297_11 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1LE_0LE0LB_0LA0RE_0LC1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1RE_0RE0RB_0RA0LE_0RC1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14297_12 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1LE_0LE0LB_0LA0RE_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1RE_0RE0RB_0RA0LE_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14297_13 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1LE_0LE0LB_0LA0RF_0LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1RE_0RE0RB_0RA0LF_0RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14297_14 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1LE_0LG0LB_0LA0RE_0LC0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1RE_0RG0RB_0RA0LE_0RC0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
