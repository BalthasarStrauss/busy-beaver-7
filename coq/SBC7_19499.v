(* SBC7_19499.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19499) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19499_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LA_1RG0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RA_1LG0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19499_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LE_---0LG_0RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RE_---0RG_0LC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19499_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LE_---0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RE_---0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19499_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LE_---1LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RE_---1RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19499_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LE_---1LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RE_---1RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19499_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LE_---1RG_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RE_---1LG_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19499_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LE_---1RG_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RE_---1LG_1RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19499_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LE_0LD0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RE_0RD0LG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19499_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LE_0LG0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RE_0RG0LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19499_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LE_0LG1RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RE_0RG1LF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19499_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LE_1LG0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RE_1RG0LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19499_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LE_1LG1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RE_1RG1LF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19499_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LE_1RG0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RE_1LG0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19499_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LF_0RG1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RF_0LG1RD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19499_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0LB0LC_1RB1LF_0RG1LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RF_0RB0RC_1LB1RF_0LG1RD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
