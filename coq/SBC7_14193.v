(* SBC7_14193.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14193) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14193_00 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE1RF_0LA1RC_0RE1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14193_01 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE---_0LA0RF_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LE---_0RA0LF_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14193_02 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE---_0LA0RF_0LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LE---_0RA0LF_0RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14193_03 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE---_0LA0RF_0LC1LG_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LE---_0RA0LF_0RC1RG_0LG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14193_04 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE---_0LA0RF_0LC1LG_0RG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LE---_0RA0LF_0RC1RG_0LG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14193_05 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE---_0LA0RF_0LC1RG_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LE---_0RA0LF_0RC1LG_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14193_06 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE0LG_0LA1RD_0LC---_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LE0RG_0RA1LD_0RC---_0LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14193_07 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE0RF_0LA0RF_0LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LE0LF_0RA0LF_0RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14193_08 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE0RG_0LA1RD_0LC---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LE0LG_0RA1LD_0RC---_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14193_09 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE1LD_0LA0RF_0LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LE1RD_0RA0LF_0RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14193_10 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE1LD_0LA0RF_0LC1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LE1RD_0RA0LF_0RC1LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14193_11 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE1LF_0LA1LC_0LC0RG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LE1RF_0RA1RC_0RC0LG_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14193_12 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE1LF_0LA1RD_0LC0RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LE1RF_0RA1LD_0RC0LG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14193_13 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE1LG_0LA1RD_0LC---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LE1RG_0RA1LD_0RC---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14193_14 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE1RD_0LA0RF_0LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LE1LD_0RA0LF_0RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
