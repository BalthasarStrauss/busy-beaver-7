(* SBC7_19763.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19763) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19763_00 : ~halts (TM_from_str "1RB1LE_1LC0LG_---0RD_0RE1RD_1LF1LB_1LA0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_---0LD_0LE1LD_1RF1RB_1RA0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19763_01 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LA1RD_---0RE_1LF0RF_0LA1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0RA1LD_---0LE_1RF0LF_0RA1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19763_02 : ~halts (TM_from_str "1RB1LE_1LC0LG_0RB1RD_---0RE_1LF0RF_0LA1RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0LB1LD_---0LE_1RF0LF_0RA1LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19763_03 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LA0LF_1RB0LD_0RD1LG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RA0RF_1LB0RD_0LD1RG_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19763_04 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LA0LF_1RB0LD_1RG1LG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RA0RF_1LB0RD_1LG1RG_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19763_05 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LA1LF_1RB0LD_1LG0RE_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RA1RF_1LB0RD_1RG0LE_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19763_06 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LA1LG_1RB1LF_0LD0LD_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RA1RG_1LB1RF_0RD0RD_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19763_07 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LA1LG_1RB1LF_1RE0LD_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RA1RG_1LB1RF_1LE0RD_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19763_08 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LE0RB_1RB0LF_1LG0LA_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RE0LB_1LB0RF_1RG0RA_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19763_09 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LE1LF_1RB0LD_1LG0RE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RE1RF_1LB0RD_1RG0LE_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19763_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LD1LD_1RA---_0RG1LF_0LB0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0RD1RD_1LA---_0LG1RF_0RB0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19763_11 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LE1LD_1RA---_0RG1LF_0LB0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0RE1RD_1LA---_0LG1RF_0RB0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19763_12 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RA0LD_1LE0LC_0LF1LF_1RC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LA0RD_1RE0RC_0RF1RF_1LC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19763_13 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RA0LD_1LE0LC_0LF1LF_1RC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LA0RD_1RE0RC_0RF1RF_1LC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19763_14 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RA0LD_1LE0LC_1LF1LG_0LG0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LA0RD_1RE0RC_1RF1RG_0RG0LD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
