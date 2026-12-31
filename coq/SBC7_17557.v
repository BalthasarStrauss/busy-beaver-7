(* SBC7_17557.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17557) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17557_00 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_0RG1RE_1LA1LE_0RA1RB_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_0LG1LE_1RA1RE_0LA1LB_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17557_01 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_1RB1LE_1LA1LE_0RA0LF_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_1LB1RE_1RA1RE_0LA0RF_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17557_02 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD0LF_1LF1LE_0LC0LD_0RF1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD0RF_1RF1RE_0RC0RD_0LF1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17557_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---0LE_1LA0LF_1RC0RF_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---0RE_1RA0RF_1LC0LF_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17557_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_1RA0LE_1LA1LF_0RB---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_1LA0RE_1RA1RF_0LB---_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17557_05 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RG_---0LE_1LF1LD_0LA0LA_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LG_---0RE_1RF1RD_0RA0RA_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17557_06 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE1RD_1LE0LG_1RB0LF_1LD1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RE1LD_1RE0RG_1LB0RF_1RD1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17557_07 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LD1LC_0LE0LB_0LF1LE_0RG---_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LG_1RD1RC_0RE0RB_0RF1RE_0LG---_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17557_08 : ~halts (TM_from_str "1RB0RA_0RC---_1RD0LD_0LE0RA_1RB0LF_1LG0RC_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC---_1LD0RD_0RE0LA_1LB0RF_1RG0LC_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17557_09 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1LA_0LE1RG_0RG1LF_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1RA_0RE1LG_0LG1RF_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17557_10 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1LA_0LE1RG_1RB1LF_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1RA_0RE1LG_1LB1RF_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17557_11 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1LA_0LE1RG_1RB1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1RA_0RE1LG_1LB1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_17557_12 : ~halts (TM_from_str "1RB0RA_0RC0LE_0RD1RG_1LA0RE_0LG1LF_1LE---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_0LD1LG_1RA0LE_0RG1RF_1RE---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17557_13 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD1RG_1LE---_1LB0RB_0LD1RB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD1LG_1RE---_1RB0LB_0RD1LB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17557_14 : ~halts (TM_from_str "1RB0RA_0RC0RA_1RD---_1LE0LG_1RB0LF_1LD1LD_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LA_1LD---_1RE0RG_1LB0RF_1RD1RD_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
