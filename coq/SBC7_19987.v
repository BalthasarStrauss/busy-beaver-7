(* SBC7_19987.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19987) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19987_00 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LF0LD_1RE0LA_0RB---_0RG0LA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19987_01 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LF0LD_1RE0LA_0RB---_0RG1RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19987_02 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RA0LD_1RE0LA_0RB---_0RG0LA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19987_03 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RA0LD_1RE0LA_0RB---_0RG0LD_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19987_04 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RA0LD_1RE0LA_0RB---_0RG1RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19987_05 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RD0LC_0LE1LD_1LA---_0RA0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_0LD0RC_0RE1RD_1RA---_0LA0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19987_06 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RD0LC_0LE1RF_1LA---_1LD0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_0LD0RC_0RE1LF_1RA---_1RD0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19987_07 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LC_0LE1LG_1RF---_1LB0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RC_0RE1RG_1LF---_1RB0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19987_08 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LC_1LE1LG_0LF---_0RA0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RC_1RE1RG_0RF---_0LA0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19987_09 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LC_1LE1LG_0RB---_0RA0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RC_1RE1RG_0LB---_0LA0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19987_10 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LC_1LE1LG_1RB---_0RA0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RC_1RE1RG_1LB---_0LA0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19987_11 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LC_1LE1LG_1RF---_1LB0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RC_1RE1RG_1LF---_1RB0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19987_12 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LC_1RE1LE_0LF0LB_0RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RC_1LE1RE_0RF0RB_0LA0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19987_13 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LC_1RE1LE_0RA0LB_0RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RC_1LE1RE_0LA0RB_0LA0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19987_14 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RA0LD_1LE1RF_0LC1LF_0RA0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1LA0RD_1RE1LF_0RC1RF_0LA0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
