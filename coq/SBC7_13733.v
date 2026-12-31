(* SBC7_13733.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13733) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13733_00 : ~halts (TM_from_str "1RB0LD_1LC1LE_0LA1RD_0RB0LC_0RF0RE_1RA1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13733_01 : ~halts (TM_from_str "1RB0LD_1LC1LE_0LF0LD_0RE---_0RC0LG_1RG1LA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_0RF0RD_0LE---_0LC0RG_1LG1RA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13733_02 : ~halts (TM_from_str "1RB0LD_1LC1LE_0LG1LD_1LA1LF_0LF1RE_0RB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_0RG1RD_1RA1RF_0RF1LE_0LB0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13733_03 : ~halts (TM_from_str "1RB0LD_1LC1LE_0LG1LD_1LA1LF_0LF1RE_0RB0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_0RG1RD_1RA1RF_0RF1LE_0LB0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13733_04 : ~halts (TM_from_str "1RB0LD_1LC1LE_1LA0LD_1LB0RG_1RF1RE_0RG0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [1] [1] [1;0] [1] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13733_05 : ~halts (TM_from_str "1RB0LD_1LC1LE_1LG1LD_1LA1LF_0LF1RE_0LB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1RG1RD_1RA1RF_0RF1LE_0RB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13733_06 : ~halts (TM_from_str "1RB0LD_1LC1LE_1LG1LD_1LA1LF_0LF1RE_0RB0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1RG1RD_1RA1RF_0RF1LE_0LB0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13733_07 : ~halts (TM_from_str "1RB0LD_1LC1LE_1LG1LD_1LA1LF_0LF1RE_0RB0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1RG1RD_1RA1RF_0RF1LE_0LB0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13733_08 : ~halts (TM_from_str "1RB0LD_1LC1LE_1LG1LD_1LA1LF_0LF1RE_0RB0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1RG1RD_1RA1RF_0RF1LE_0LB0LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13733_09 : ~halts (TM_from_str "1RB0LD_1LC1LE_1LG1LD_1LA1LF_0LF1RE_0RB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1RG1RD_1RA1RF_0RF1LE_0LB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13733_10 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RA1LD_1LE1LF_0LC0RE_0LB0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LA1RD_1RE1RF_0RC0LE_0RB0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13733_11 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RA1LD_1LE1LF_0LC0RE_0LB0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LA1RD_1RE1RF_0RC0LE_0RB0RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13733_12 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RA1LD_1LE1LF_0LC0RE_0LB0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LA1RD_1RE1RF_0RC0LE_0RB0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13733_13 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RA1LD_1LE1LF_0LC0RE_0LB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LA1RD_1RE1RF_0RC0LE_0RB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13733_14 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RA1LD_1LE1LF_0LC0RE_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LA1RD_1RE1RF_0RC0LE_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.
