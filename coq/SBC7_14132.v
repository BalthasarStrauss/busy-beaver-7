(* SBC7_14132.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14132) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14132_00 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LC_1LA0LG_1RG---_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RC_1RA0RG_1LG---_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14132_01 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LC_1LA0RG_1LD---_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RC_1RA0LG_1RD---_0LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14132_02 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LC_1LA1LF_1LD1RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RC_1RA1RF_1RD1LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14132_03 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LC_1LA1RB_0LG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RC_1RA1LB_0RG---_1LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14132_04 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LC_1LA1RB_1LG---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RC_1RA1LB_1RG---_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14132_05 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LC_1LA1RB_1LG---_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RC_1RA1LB_1RG---_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14132_06 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LC_1LA1RB_1LG---_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RC_1RA1LB_1RG---_1LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14132_07 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LC_1LA1RB_1LG---_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RC_1RA1LB_1RG---_1LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14132_08 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LC_1LF1RB_1LD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RC_1RF1LB_1RD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14132_09 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LC_1LF1RB_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RC_1RF1LB_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14132_10 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LC_1LF1RB_1LD1RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RC_1RF1LB_1RD1LG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14132_11 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LE_1LA1RB_1LG---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RE_1RA1LB_1RG---_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14132_12 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LE_1LA1RB_1LG---_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RE_1RA1LB_1RG---_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14132_13 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LG_1LA1RB_1LD---_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RG_1RA1LB_1RD---_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14132_14 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LG_1LA1RB_1LD---_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RG_1RA1LB_1RD---_0LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
