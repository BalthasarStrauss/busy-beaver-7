(* SBC7_16323.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16323) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16323_00 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RF_1LB0RA_0LE1LD_0RG0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16323_01 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD---_1LA0LF_0RF0RA_0LA0LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1LD---_1RA0RF_0LF0LA_0RA0RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16323_02 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD---_1LA0LF_0RF0RA_0LA0LG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1LD---_1RA0RF_0LF0LA_0RA0RG_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16323_03 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD---_1LA0LG_0RF0RA_1LD0LF_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1LD---_1RA0RG_0LF0LA_1RD0RF_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16323_04 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD0LE_0LC0RA_1LC1RF_0RG---_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16323_05 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD0LF_1LA0LG_0RC0RA_1LD---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1LD0RF_1RA0RG_0LC0LA_1RD---_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16323_06 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD1LD_1LA0LG_1RF0RA_---0LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1LD1RD_1RA0RG_1LF0LA_---0RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16323_07 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD1RD_1LA0LG_1LD0RF_---1RB_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1LD1LD_1RA0RG_1RD0LF_---1LB_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16323_08 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD1RD_1LA0LG_1LD0RF_---1RB_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1LD1LD_1RA0RG_1RD0LF_---1LB_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16323_09 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD1RD_1LA0LG_1LD0RF_---1RB_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1LD1LD_1RA0RG_1RD0LF_---1LB_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16323_10 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LC1RD_1LA0LF_0LD0LA_1LG1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_0RC1LD_1RA0RF_0RD0RA_1RG1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16323_11 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LD0RG_1LA1RD_0RG0LF_0RB---_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16323_12 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD0LB_1LE1RA_1LF0RG_0RC0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16323_13 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD0LB_1LE1RA_1LF1RG_0RC1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16323_14 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD0LC_1LE1RG_0LB0RF_1LB0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
