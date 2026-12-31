(* SBC7_16511.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16511) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16511_00 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1LA_0LE0RE_1RB1LF_0LB1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1RA_0RE0LE_1LB1RF_0RB1LC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16511_01 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1LA_0LE0RE_1RB1LF_0LB1RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1RA_0RE0LE_1LB1RF_0RB1LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16511_02 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1LA_0LE0RG_1RB1LF_0LB1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1RA_0RE0LG_1LB1RF_0RB1LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16511_03 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1LE_0LE---_0RF1RF_0LA0RF_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1RE_0RE---_0LF1LF_0RA0LF_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16511_04 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1LE_0LE---_0RF1RF_0LA0RF_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1RE_0RE---_0LF1LF_0RA0LF_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16511_05 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1LE_0LE---_0RF1RF_0LA0RF_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1RE_0RE---_0LF1LF_0RA0LF_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16511_06 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1LE_0LE---_0RF1RF_0LA0RF_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1RE_0RE---_0LF1LF_0RA0LF_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16511_07 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1LE_0LE---_0RF1RF_0LA0RF_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1RE_0RE---_0LF1LF_0RA0LF_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16511_08 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1LE_0LE---_0RF1RF_0LA0RF_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1RE_0RE---_0LF1LF_0RA0LF_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16511_09 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1LE_0LE0RA_1RB1LF_0LB1RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1RE_0RE0LA_1LB1RF_0RB1LA_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16511_10 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1LE_0LE0RE_1RB1LF_0LB1RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1RE_0RE0LE_1LB1RF_0RB1LA_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16511_11 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0LE_0RE1LF_0LA---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0RE_0LE1RF_0RA---_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16511_12 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RA_1RB1LF_0RA1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0LA1RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16511_13 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RA_1RB1RF_0LA---_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LA_1LB1LF_0RA---_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16511_14 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RE_0RE1LF_0LA---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LE_0LE1RF_0RA---_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.
