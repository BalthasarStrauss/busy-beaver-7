(* SBC7_19498.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19498) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19498_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LB_1RA0LF_1RB1LE_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RB_1LA0RF_1LB1RE_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19498_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LB_1RA0LF_1RB1LE_1LD1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RB_1LA0RF_1LB1RE_1RD1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19498_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LC_0LB0LF_1RB1LA_1LD1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RC_0RB0RF_1LB1RA_1RD1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19498_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LC_0LB0LF_1RB1LE_1LD1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RC_0RB0RF_1LB1RE_1RD1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19498_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LA_---0LG_0RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RA_---0RG_0LC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19498_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LA_---0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RA_---0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19498_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LA_---1LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RA_---1RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19498_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LA_---1LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RA_---1RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19498_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LA_---1RG_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RA_---1LG_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19498_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LA_---1RG_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RA_---1LG_1RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19498_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LA_0LD0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RA_0RD0LG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19498_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LA_0LG0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RA_0RG0LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19498_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LA_0LG1RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RA_0RG1LF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19498_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LA_1LG0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RA_1RG0LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19498_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LA_1LG1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RA_1RG1LF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
