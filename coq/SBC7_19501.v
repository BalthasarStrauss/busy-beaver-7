(* SBC7_19501.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19501) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19501_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LG_0LB0LC_1RF1LE_1LA0RE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RG_0RB0RC_1LF1RE_1RA0LE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19501_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LG_1LB0LC_1LA0RF_1RE1LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RG_1RB0RC_1RA0LF_1LE1RF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19501_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LG_1RE0LC_1RB1LF_1RB0LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RG_1LE0RC_1LB1RF_1LB0RB_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19501_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RD_0LB0LF_1RB1LA_1LD1LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LD_0RB0RF_1LB1RA_1RD1RG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19501_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RD_0LB0LF_1RB1LE_1LD1LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LD_0RB0RF_1LB1RE_1RD1RG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19501_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_0LB0LC_1RB1LA_0LF0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LF_0RB0RC_1LB1RA_0RF0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19501_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_0LB0LC_1RB1LA_0LG---_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LF_0RB0RC_1LB1RA_0RG---_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19501_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_0LB0LC_1RB1LA_0LG---_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LF_0RB0RC_1LB1RA_0RG---_1RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19501_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_0LB0LC_1RB1LA_0LG0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LF_0RB0RC_1LB1RA_0RG0LD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19501_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_0LB0LC_1RB1LA_0LG1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LF_0RB0RC_1LB1RA_0RG1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19501_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_0LB0LC_1RB1LE_0LF0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LF_0RB0RC_1LB1RE_0RF0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19501_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_0LB0LC_1RB1LE_0LG---_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LF_0RB0RC_1LB1RE_0RG---_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19501_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_0LB0LC_1RB1LE_0LG---_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LF_0RB0RC_1LB1RE_0RG---_1RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19501_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_0LB0LC_1RB1LE_0LG0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LF_0RB0RC_1LB1RE_0RG0LD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19501_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_0LB0LC_1RB1LE_0LG1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LF_0RB0RC_1LB1RE_0RG1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
