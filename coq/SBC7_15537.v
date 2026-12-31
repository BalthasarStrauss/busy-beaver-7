(* SBC7_15537.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15537) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15537_00 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1LE_0LA0LD_0RF---_1LB1RB_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1RE_0RA0RD_0LF---_1RB1LB_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15537_01 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1LF_0RE0LE_0LA1LE_0RB---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1RF_0LE0RE_0RA1RE_0LB---_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15537_02 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1LF_0RE0LE_0LA1LE_0RB---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1RF_0LE0RE_0RA1RE_0LB---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15537_03 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1LF_0RE0LG_0LA1LE_0RB---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1RF_0LE0RG_0RA1RE_0LB---_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15537_04 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1RB_0RE0LF_1LB1LF_0LA---_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1LB_0LE0RF_1RB1RF_0RA---_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15537_05 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1RE_0LA0LG_0RC1LF_---0RB_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1LE_0RA0RG_0LC1RF_---0LB_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_15537_06 : ~halts (TM_from_str "1RB1LC_0RC1LA_1LD0RF_0RD1LE_0LA---_0RG0LD_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RA_1RD0LF_0LD1RE_0RA---_0LG0RD_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_15537_07 : ~halts (TM_from_str "1RB1LC_0RC1LA_1LD0RF_0RD1LE_0LA---_0RG0RD_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RA_1RD0LF_0LD1RE_0RA---_0LG0LD_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_15537_08 : ~halts (TM_from_str "1RB1LC_0RC1LA_1LD0RF_0RD1LE_0LA---_1RG0LD_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RA_1RD0LF_0LD1RE_0RA---_1LG0RD_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_15537_09 : ~halts (TM_from_str "1RB1LC_0RC1LA_1LD0RF_0RD1LE_0LA---_1RG0RD_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RA_1RD0LF_0LD1RE_0RA---_1LG0LD_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15537_10 : ~halts (TM_from_str "1RB1LC_0RC1LA_1LD0RF_0RE0LE_0LA1LE_1RG0RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RA_1RD0LF_0LE0RE_0RA1RE_1LG0LE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_15537_11 : ~halts (TM_from_str "1RB1LC_0RC1LA_1LD0RF_1RE1LG_1LE1LF_1LA0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RA_1RD0LF_1LE1RG_1RE1RF_1RA0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15537_12 : ~halts (TM_from_str "1RB1LC_0RC1LB_0LD0RF_0RE0LF_1LF---_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RB_0RD0LF_0LE0RF_1RF---_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15537_13 : ~halts (TM_from_str "1RB1LC_0RC1LB_0LD0RF_0RE0LF_1LF---_0LA1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RB_0RD0LF_0LE0RF_1RF---_0RA1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15537_14 : ~halts (TM_from_str "1RB1LC_0RC1LB_0LD0RF_0RE1LD_1LF0LF_0LA1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RB_0RD0LF_0LE1RD_1RF0RF_0RA1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
