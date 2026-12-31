(* SBC7_14307.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14307) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14307_00 : ~halts (TM_from_str "1RB0LG_0LB0LC_0LD1RE_1RE1LF_0RF0LA_1LC0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0RC_0RD1LE_1LE1RF_0LF0RA_1RC0LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_14307_01 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD---_1RD1RE_1LF0RA_0RD0LG_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14307_02 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD0RF_0LE1RC_1RC1LF_0LA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD0LF_0RE1LC_1LC1RF_0RA0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14307_03 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1LB_1LE0LG_0RC0LF_1LA---_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD1RB_1RE0RG_0LC0RF_1RA---_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14307_04 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1LB_1LE0RC_0RC0LF_1LA---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD1RB_1RE0LC_0LC0RF_1RA---_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14307_05 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1LB_1LE0RC_0RC0LF_1LA---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD1RB_1RE0LC_0LC0RF_1RA---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14307_06 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1LB_1LE0RC_1RB0LF_1LA---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD1RB_1RE0LC_1LB0RF_1RA---_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14307_07 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1LB_1LE0RC_1RB0LF_1LA---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD1RB_1RE0LC_1LB0RF_1RA---_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14307_08 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1LB_1LE0RC_1RB0LF_1LA---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD1RB_1RE0LC_1LB0RF_1RA---_0RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14307_09 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1LB_1LE0RC_1RB0LF_1LA---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD1RB_1RE0LC_1LB0RF_1RA---_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14307_10 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1LB_1LE0RC_1RB0LF_1LA---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD1RB_1RE0LC_1LB0RF_1RA---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14307_11 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1LB_1LE0RC_1RB0LF_1LA---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD1RB_1RE0LC_1LB0RF_1RA---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14307_12 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1LE_0RE0RB_1LF0LA_0LC1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD1RE_0LE0LB_1RF0RA_0RC1LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14307_13 : ~halts (TM_from_str "1RB0LG_0LB1LC_0LD0LF_1RC0RE_1RF---_1LG0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB1RC_0RD0RF_1LC0LE_1LF---_1RG0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G F [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14307_14 : ~halts (TM_from_str "1RB0LG_0LB1RC_0LD---_0LA1RE_0RF0RA_1LD1RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
