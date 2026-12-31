(* SBC7_14231.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14231) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14231_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LA0RG_0RB1LA_1RB0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RD_1RA0LG_0LB1RA_1LB0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14231_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LA0RG_0RB1LA_1RB0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RD_1RA0LG_0LB1RA_1LB0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14231_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LA0RG_0RB1LA_1RB0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RD_1RA0LG_0LB1RA_1LB0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14231_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LA1LG_0RB1LA_1RB0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RD_1RA1RG_0LB1RA_1LB0RE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14231_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LA1LG_0RB1LA_1RB0LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RD_1RA1RG_0LB1RA_1LB0RE_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14231_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LA1LG_0RB1LA_1RB0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RD_1RA1RG_0LB1RA_1LB0RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14231_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LA1RG_0RB1LA_1RB0LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RD_1RA1LG_0LB1RA_1LB0RE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14231_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LA1RG_0RB1LA_1RB0LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RD_1RA1LG_0LB1RA_1LB0RE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14231_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0RC_1RB---_1LF0LA_0LG1RE_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0LC_1LB---_1RF0RA_0RG1LE_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_14231_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LA1LC_0RG1RA_0LC0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RA1RC_0LG1LA_0RC0LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D A [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14231_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LC_1LA0RE_0RA1LA_0LD0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RC_1RA0LE_0LA1RA_0RD0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14231_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LC_1LA0RE_0RA1LA_0LD1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RC_1RA0LE_0LA1RA_0RD1RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14231_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LC_1LA0RE_0RA1LA_0LD1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RC_1RA0LE_0LA1RA_0RD1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14231_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_0LE1LE_0RA0LD_0LG---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_0RE1RE_0LA0RD_0RG---_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14231_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_1LA1LD_0RA0LE_0LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_1RA1RD_0LA0RE_0RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
