(* SBC7_3275.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3275) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3275_00 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LC_1LC0LG_1RB1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RC_1RC0RG_1LB1RB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3275_01 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LC_1LC0RA_1RB0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RC_1RC0LA_1LB0LG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3275_02 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LC_1LC0RA_1RB0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RC_1RC0LA_1LB0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3275_03 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LC_1LC0RA_1RB1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RC_1RC0LA_1LB1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3275_04 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LC_1LC0RA_1RB1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RC_1RC0LA_1LB1LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3275_05 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LC_1LC0RA_1RB1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RC_1RC0LA_1LB1LG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3275_06 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LC_1LC0RF_1RB0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RC_1RC0LF_1LB0LG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3275_07 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LC_1LC0RF_1RB0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RC_1RC0LF_1LB0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3275_08 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LC_1LC0RF_1RB1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RC_1RC0LF_1LB1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3275_09 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LC_1LC0RF_1RB1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RC_1RC0LF_1LB1LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3275_10 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LC_1LC0RF_1RB1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RC_1RC0LF_1LB1LG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3275_11 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LC_1LC0RG_1RB0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RC_1RC0LG_1LB0LG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3275_12 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LC_1LC0RG_1RB0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RC_1RC0LG_1LB0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_3275_13 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LC_1LC1LB_1RB0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RC_1RC1RB_1LB0LG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3275_14 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LC_1LC1LB_1RB0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RC_1RC1RB_1LB0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
