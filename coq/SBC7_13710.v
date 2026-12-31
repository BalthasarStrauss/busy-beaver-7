(* SBC7_13710.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13710) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13710_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF0RA_0RE---_1LC1RF_0RG0LA_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13710_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF1RA_0RB0LE_0LF1LG_1RD1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RF1LA_0LB0RE_0RF1RG_1LD1RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13710_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG0LD_0LE1LF_1RA1LG_1LD---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13710_03 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1LA_0LB0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1RA_0RB0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13710_04 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1LA_0LB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1RA_0RB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13710_05 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1LA_0LB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1RA_0RB0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13710_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1LA_0LB0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1RA_0RB0LA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13710_07 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1LA_0LB0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1RA_0RB0LA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13710_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1LA_0LB0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1RA_0RB0LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13710_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1LA_0LB0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1RA_0RB0LA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13710_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1LA_0LB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1RA_0RB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13710_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1LE_0LB0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1RE_0RB0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13710_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1LE_0LB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1RE_0RB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13710_13 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1LE_0LB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1RE_0RB0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13710_14 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1LE_0LB0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1RE_0RB0LA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
