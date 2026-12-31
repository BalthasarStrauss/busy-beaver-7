(* SBC7_19065.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19065) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19065_00 : ~halts (TM_from_str "1RB0RE_1RC1LD_0RD0LF_1LE1LF_0LB1RC_0RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RD_0LD0RF_1RE1RF_0RB1LC_0LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19065_01 : ~halts (TM_from_str "1RB0RE_1RC1LD_0RD0LG_1LE1LF_0LB1RC_0RA---_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RD_0LD0RG_1RE1RF_0RB1LC_0LA---_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19065_02 : ~halts (TM_from_str "1RB0RE_1RC1LD_0RD1RD_1LE1LF_0LB1RC_0RA0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RD_0LD1LD_1RE1RF_0RB1LC_0LA0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19065_03 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LB---_0LF1RA_1RA0RD_1RD0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19065_04 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LB1RA_1LG1RE_---0LF_0RG0LG_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19065_05 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD0RA_1LE0LD_0LA0LF_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD0LA_1RE0RD_0RA0RF_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19065_06 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD0RA_1LE0LD_0LA0LF_0LG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD0LA_1RE0RD_0RA0RF_0RG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19065_07 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD0RA_1LE0LD_0LA0LF_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD0LA_1RE0RD_0RA0RF_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19065_08 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD0RA_1LE0LD_0LA0LF_1LG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD0LA_1RE0RD_0RA0RF_1RG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19065_09 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD0RB_1LE0LD_0LA0LF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD0LB_1RE0RD_0RA0RF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19065_10 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD0RE_1RF0LC_0LB1RG_---1RA_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19065_11 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD1RF_0LA1LA_0RG0LC_1RA---_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19065_12 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD1RF_0LA1LA_0RG0LC_1RA---_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19065_13 : ~halts (TM_from_str "1RB0RE_1RC1LF_0LD---_1RG1RE_1LD0LB_0RF1LC_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19065_14 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD---_1LE1LG_0LB1LC_0LG0LC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD---_1RE1RG_0RB1RC_0RG0RC_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
