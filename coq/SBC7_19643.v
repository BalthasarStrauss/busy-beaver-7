(* SBC7_19643.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19643) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19643_00 : ~halts (TM_from_str "1RB1LE_0LC---_1RE1LD_0LE0RA_0RF0LB_1LG0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LE1RD_0RE0LA_0LF0RB_1RG0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19643_01 : ~halts (TM_from_str "1RB1LE_0LC---_1RF0LD_1LE0RG_1LC0LA_1RD1RF_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19643_02 : ~halts (TM_from_str "1RB1LE_0LC0LA_0LA1RD_0RE1LB_1LF0RC_1RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RA_0RA1LD_0LE1RB_1RF0LC_1LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19643_03 : ~halts (TM_from_str "1RB1LE_0LC0LA_0LA1RD_0RE1LB_1LF0RC_1RD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RA_0RA1LD_0LE1RB_1RF0LC_1LD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19643_04 : ~halts (TM_from_str "1RB1LE_0LC0LA_0LF1RD_0RE1LB_1LF0RC_1RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RA_0RF1LD_0LE1RB_1RF0LC_1LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19643_05 : ~halts (TM_from_str "1RB1LE_0LC0LA_1RD1LD_0RE0RC_1LF1RC_0LB0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RA_1LD1RD_0LE0LC_1RF1LC_0RB0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19643_06 : ~halts (TM_from_str "1RB1LE_0LC0LB_0LA1RD_0RE1LG_1LC0LF_0RG---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RB_0RA1LD_0LE1RG_1RC0RF_0LG---_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19643_07 : ~halts (TM_from_str "1RB1LE_0LC0LC_0LA1RD_0RE0LB_0LF0RC_0RG1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RC_0RA1LD_0LE0RB_0RF0LC_0LG1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19643_08 : ~halts (TM_from_str "1RB1LE_0LC0LD_1RE1LA_---1LB_1RF1RB_0RG1RF_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19643_09 : ~halts (TM_from_str "1RB1LE_0LC0LE_1RB0RD_1LE---_0LF0RG_1RA0LA_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_19643_10 : ~halts (TM_from_str "1RB1LE_0LC0LE_1RD1LB_0RA0RE_0RF0LD_0RG1RC_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_19643_11 : ~halts (TM_from_str "1RB1LE_0LC0LE_1RD1LB_0RA0RE_0RF0LG_1RA1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19643_12 : ~halts (TM_from_str "1RB1LE_0LC0LF_---1RD_0RE0LB_1LF0RF_0LA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_---1LD_0LE0RB_1RF0LF_0RA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19643_13 : ~halts (TM_from_str "1RB1LE_0LC0LF_---1RD_0RE1RF_1LF0RF_0LA1LG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_---1LD_0LE1LF_1RF0LF_0RA1RG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19643_14 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC1LF_0RG---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC1RF_0LG---_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
