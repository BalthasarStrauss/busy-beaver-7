(* SBC7_17927.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17927) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17927_00 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1LE_0RE0LG_1LF0RF_0LC0RG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1LD1RE_0LE0RG_1RF0LF_0RC0LG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17927_01 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0RG_1RE1LF_0RF0LG_1LC0RC_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0RD0LG_1LE1RF_0LF0RG_1RC0LC_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17927_02 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RD_0LE0LF_1RB1LC_0RA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LD_0RE0RF_1LB1RC_0LA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17927_03 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RD_0LE0LG_0RF1LC_0LA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LD_0RE0RG_0LF1RC_0RA0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17927_04 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE0LG_1RB1LC_1LA0RG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE0RG_1LB1RC_1RA0LG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17927_05 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE0LG_1RB1LC_1LA0RG_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE0RG_1LB1RC_1RA0LG_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17927_06 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE1RF_1RB1LC_1LA0LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE1LF_1LB1RC_1RA0RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17927_07 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE1RF_1RB1LC_1LA0LG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE1LF_1LB1RC_1RA0RG_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17927_08 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RB_0LE0RB_1RB1LC_0LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LB_0RE0LB_1LB1RC_0RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17927_09 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE0LF_1RB1LC_0RA---_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE0RF_1LB1RC_0LA---_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17927_10 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE0LF_1RB1LC_0RA---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE0RF_1LB1RC_0LA---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17927_11 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE0RF_0RF1LC_0LA0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE0LF_0LF1RC_0RA0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17927_12 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE0RF_1RB1LC_0LA0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE0LF_1LB1RC_0RA0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17927_13 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE1RB_1RB1LF_0LB1LA_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE1LB_1LB1RF_0RB1RA_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17927_14 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE0RB_1RB1LC_0LA0RD_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE0LB_1LB1RC_0RA0LD_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
