(* SBC7_16513.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16513) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16513_00 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD0LB_1LE0RF_1LF1RC_0LA1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD0RB_1RE0LF_1RF1LC_0RA1RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_16513_01 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD0LC_1LE1RB_0LF1LB_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD0RC_1RE1LB_0RF1RB_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [1] [0;0;1] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16513_02 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD0LD_0RE1RB_1LF0LF_0LA---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD0RD_0LE1LB_1RF0RF_0RA---_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16513_03 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD0RG_1LE---_1LF0LE_0LA1RB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD0LG_1RE---_1RF0RE_0RA1LB_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16513_04 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1LE_1LB1RB_0LF0RF_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1RE_1RB1LB_0RF0LF_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [0] [0] [0;1;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16513_05 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1LF_0RE1RB_1LB0LF_0LA---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1RF_0LE1LB_1RB0RF_0RA---_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16513_06 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1LF_0RE1RB_1LF0LF_0LA---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1RF_0LE1LB_1RF0RF_0RA---_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16513_07 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1LF_1LE1RC_0LA0RF_0LD0RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1RF_1RE1LC_0RA0LF_0RD0LC_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G E [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16513_08 : ~halts (TM_from_str "1RB1LG_0RC0LE_1LD0RE_1RE---_0LA1LF_0RC0LA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_1RD0LE_1LE---_0RA1RF_0LC0RA_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16513_09 : ~halts (TM_from_str "1RB1LG_0RC0LE_1LD0RG_0RB0RA_1LF0RB_1RC1LD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16513_10 : ~halts (TM_from_str "1RB1LG_0RC0LE_1LD0RG_0RE---_0LB1LF_0LA0RD_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_1RD0LG_0LE---_0RB1RF_0RA0LD_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16513_11 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD---_1LE0RA_0RG1LF_0LD0RF_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD---_1RE0LA_0LG1RF_0RD0LF_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16513_12 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD---_1LE0RA_1RG1LF_0LD0RF_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD---_1RE0LA_1LG1RF_0RD0LF_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_16513_13 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0LF_1LB0RE_0RD0LC_0LA---_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0RF_1RB0LE_0LD0RC_0RA---_1LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E G C [0] [1] [1;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16513_14 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0LF_1LE0RA_0RF1LF_0LD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0RF_1RE0LA_0LF1RF_0RD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
