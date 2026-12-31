(* SBC7_15380.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15380) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_15380_00 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1LF_1RA1RE_0RD0RG_0LA1LE_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [0;1;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_15380_01 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1LF_1RA1RE_0RD0RG_0LA1LE_1RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [0;1;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15380_02 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1LG_0RF0RE_0RD1RD_1LF0LC_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD1RG_0LF0LE_0LD1LD_1RF0RC_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15380_03 : ~halts (TM_from_str "1RB1LC_0LA0LA_1LD0LG_1RE0LA_0LF0RE_0RD1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1RD0RG_1LE0RA_0RF0LE_0LD1LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15380_04 : ~halts (TM_from_str "1RB1LC_0LA0LA_1LD0LG_1RE0LA_1LD0RF_1RE0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1RD0RG_1LE0RA_1RD0LF_1LE0LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15380_05 : ~halts (TM_from_str "1RB1LC_0LA0LA_1LD0LG_1RE0LA_1LD0RF_1RE0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1RD0RG_1LE0RA_1RD0LF_1LE0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15380_06 : ~halts (TM_from_str "1RB1LC_0LA0LA_1LD0LG_1RE0LA_1RF0RE_1LD0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1RD0RG_1LE0RA_1LF0LE_1RD0LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15380_07 : ~halts (TM_from_str "1RB1LC_0LA0LA_1LD0LG_1RE0RF_1LD0RD_1RE1LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1RD0RG_1LE0LF_1RD0LD_1LE1RB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15380_08 : ~halts (TM_from_str "1RB1LC_0LA0LA_1LD0LG_1RE1RF_1LD0RD_0LE1LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1RD0RG_1LE1LF_1RD0LD_0RE1RB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_15380_09 : ~halts (TM_from_str "1RB1LC_0LA0LA_1RD0LG_0LB1RE_0RF---_0RG0RC_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1LD0RG_0RB1LE_0LF---_0LG0LC_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G C [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=101000 d1a=101 *)
Lemma sbc7_15380_10 : ~halts (TM_from_str "1RB1LC_0LA0LA_1RD0LG_1LB1RE_0RF---_0RG0RC_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1LD0RG_1RB1LE_0LF---_0LG0LC_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G C [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;1;0;0;0] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=101000 d1a=101 *)
Lemma sbc7_15380_11 : ~halts (TM_from_str "1RB1LC_0LA0LA_1RD0LG_1LG1RE_0RF---_0RG0RC_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1LD0RG_1RG1LE_0LF---_0LG0LC_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G C [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;1;0;0;0] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15380_12 : ~halts (TM_from_str "1RB1LC_0LA0LB_0LD0LG_0RE0RC_1RF0RB_1LB1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0RD0RG_0LE0LC_1LF0LB_1RB1LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15380_13 : ~halts (TM_from_str "1RB1LC_0LA0LB_0LD0LG_0RE0RE_1RF1LC_1LB1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0RD0RG_0LE0LE_1LF1RC_1RB1LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15380_14 : ~halts (TM_from_str "1RB1LC_0LA0LB_1LD0RD_0LE0LG_1RF1RB_0RC1LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_1RD0LD_0RE0RG_1LF1LB_0LC1RE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
