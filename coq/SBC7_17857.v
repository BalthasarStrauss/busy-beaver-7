(* SBC7_17857.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17857) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17857_00 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1LE_0LE1RG_1RB1LF_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1RE_0RE1LG_1LB1RF_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17857_01 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1LE_0LE1RG_1RB1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1RE_0RE1LG_1LB1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17857_02 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD1RF_1LE---_1LF0RF_0LA0LG_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD1LF_1RE---_1RF0LF_0RA0RG_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17857_03 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD1RF_1LE---_1LF0RF_0LA1LG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD1LF_1RE---_1RF0LF_0RA1RG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17857_04 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD1RF_1LE---_1LF0LD_0LA0RG_1LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LC_1RD1LF_1RE---_1RF0RD_0RA0LG_1RG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17857_05 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD0LF_1LE0LA_1LF0LE_1RD1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LC_1LD0RF_1RE0RA_1RF0RE_1LD1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F E [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_17857_06 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD1LG_1LE0LA_0LF0LE_1LC1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LC_1LD1RG_1RE0RA_0RF0RE_1RC1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17857_07 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0RC_1LE---_1LF0LD_0LA0LC_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD0LC_1RE---_1RF0RD_0RA0RC_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_17857_08 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0RC_1LE---_1LF0RF_0LA1LC_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD0LC_1RE---_1RF0LF_0RA1RC_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17857_09 : ~halts (TM_from_str "1RB0RA_0RC1RA_1LD1LA_1LE1LF_0LF0LC_1LG0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LA_1RD1RA_1RE1RF_0RF0RC_1RG0RE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D F [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17857_10 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LC1LD_0LA0LE_1LF0LC_0LD0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RC1RD_0RA0RE_1RF0RC_0RD0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17857_11 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LC1LD_0LA0LE_1LF0LF_1RG1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RC1RD_0RA0RE_1RF0RF_1LG1RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17857_12 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE---_1RB1LF_0LA0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE---_1LB1RF_0RA0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17857_13 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LE_0LG1LF_0LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RE_0RG1RF_0RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17857_14 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LE_1RG1LF_0LA0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RE_1LG1RF_0RA0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
