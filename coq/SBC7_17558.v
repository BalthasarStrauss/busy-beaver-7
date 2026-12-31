(* SBC7_17558.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17558) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17558_00 : ~halts (TM_from_str "1RB0RA_0RC0RA_1RD---_1LE0LG_1RB0LF_1LD1LD_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LA_1LD---_1RE0RG_1LB0RF_1RD1RD_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17558_01 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD1RF_1LE---_1LF0LD_0LA0LG_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LC_1RD1LF_1RE---_1RF0RD_0RA0RG_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17558_02 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD1RF_1LE---_1LF0RF_0LA0LG_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LC_1RD1LF_1RE---_1RF0LF_0RA0RG_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17558_03 : ~halts (TM_from_str "1RB0RA_0RC1RA_1LD1LA_1LE1LF_0LF0LC_1LG0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LA_1RD1RA_1RE1RF_0RF0RC_1RG0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17558_04 : ~halts (TM_from_str "1RB0RA_0RC1RA_1LD1LA_1LE1LG_0LF0LC_0RA0LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LA_1RD1RA_1RE1RG_0RF0RC_0LA0RE_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17558_05 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LC1LD_0LA0LE_0LF0LC_0LA0LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RC1RD_0RA0RE_0RF0RC_0RA0RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17558_06 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LC1LD_0LA0LE_1LF0LC_0LG1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RC1RD_0RA0RE_1RF0RC_0RG1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17558_07 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LC1LD_0LA0LE_1LF0LF_1RG1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RC1RD_0RA0RE_1RF0RF_1LG1RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17558_08 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LC1LD_0LA0LE_1LG0LF_---1LD_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RC1RD_0RA0RE_1RG0RF_---1RD_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17558_09 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LE_1LC---_0LA0LF_1LG0LC_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RE_1RC---_0RA0RF_1RG0RC_1LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17558_10 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LE_0LG1LF_0LA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RE_0RG1RF_0RA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_17558_11 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0LB_1LE0LD_1LA1LF_0RD0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD0RB_1RE0RD_1RA1RF_0LD0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17558_12 : ~halts (TM_from_str "1RB0RA_1LB0RC_1RD1LD_0LE0RC_0LF1LG_1LC0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0LC_1LD1RD_0RE0LC_0RF1RG_1RC0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17558_13 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RB0LD_1LB1LF_1LF1RF_0RA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LB0RD_1RB1RF_1RF1LF_0LA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17558_14 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RE0LD_1LB1LG_0LC1RF_1LE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LE0RD_1RB1RG_0RC1LF_1RE0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
