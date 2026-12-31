(* SBC7_16263.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16263) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16263_00 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LE0LB_1RB1LF_0LD0LG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RE0RB_1LB1RF_0RD0RG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16263_01 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LE0LB_1RB1LF_0LD0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RE0RB_1LB1RF_0RD0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16263_02 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LE0LB_1RB1LF_0LG0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RE0RB_1LB1RF_0RG0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16263_03 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LE0LB_1RB1LF_0LG0RE_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RE0RB_1LB1RF_0RG0LE_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16263_04 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LE0LB_1RB1LF_1RE0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RE0RB_1LB1RF_1LE0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16263_05 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1RA1LB_1RB1LF_0LD0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1LA1RB_1LB1RF_0RD0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16263_06 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LA1RD_---0LE_0LG1RF_0RE0LB_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0RA1LD_---0RE_0RG1LF_0LE0RB_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16263_07 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LA1RD_---0RE_0LF1RG_0RB0LC_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0RA1LD_---0LE_0RF1LG_0LB0RC_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16263_08 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LD1LD_1LA---_1RB0LF_1LA1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0RD1RD_1RA---_1LB0RF_1RA1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16263_09 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LD1LD_1LE---_1RB0LF_0RC1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0RD1RD_1RE---_1LB0RF_0LC1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16263_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LD1LD_1LE---_1RB0LF_1LE1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0RD1RD_1RE---_1LB0RF_1RE1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16263_11 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LD1LD_1LE0LA_1RB1LF_0LG0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0RD1RD_1RE0RA_1LB1RF_0RG0RD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16263_12 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LD1LD_1RA---_1RB1LF_0LB0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0RD1RD_1LA---_1LB1RF_0RB0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16263_13 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LD1LD_1RA---_1RB1LF_0LB0LG_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0RD1RD_1LA---_1LB1RF_0RB0RG_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16263_14 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LD1RC_1LA0RB_0LF---_0LG0RA_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0RD1LC_1RA0LB_0RF---_0RG0LA_1LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.
