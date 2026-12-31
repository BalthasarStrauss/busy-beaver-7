(* SBC7_17828.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17828) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17828_00 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE0RF_0RA1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE0LF_0LA1RF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17828_01 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE0RF_1RA1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE0LF_1LA1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17828_02 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE0RF_1RG1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE0LF_1LG1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17828_03 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RB_1LG1LF_0LA0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LB_1RG1RF_0RA0LC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17828_04 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RG_1RA1LF_0LA1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LG_1LA1RF_0RA1RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17828_05 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RA_1RB0LE_1LF1LG_0LD1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LA_1LB0RE_1RF1RG_0RD1RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17828_06 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RG_1RB1LG_0RF1RE_1LC---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LG_1LB1RG_0LF1LE_1RC---_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17828_07 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC0RA_1LE1LA_0LA0LG_1LD1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC0LA_1RE1RA_0RA0RG_1RD1LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_17828_08 : ~halts (TM_from_str "1RB0LD_1LC---_0RF1LD_1LE1LF_1RA0LA_1RG1RA_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_0LF1RD_1RE1RF_1LA0RA_1LG1LA_1RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1;0;1] [0] [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17828_09 : ~halts (TM_from_str "1RB0LD_1LC0LC_0LA0RD_0RG1RE_1LF1RB_1LB0LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RC_0RA0LD_0LG1LE_1RF1LB_1RB0RF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17828_10 : ~halts (TM_from_str "1RB0LD_1LC0LC_1LG0RD_1LF1RE_1LA1RB_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RC_1RG0LD_1RF1LE_1RA1LB_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17828_11 : ~halts (TM_from_str "1RB0LD_1LC0LF_1LF0RD_1LB1RE_1LA0RG_0LA---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RF_1RF0LD_1RB1LE_1RA0LG_0RA---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17828_12 : ~halts (TM_from_str "1RB0LD_1LC0LF_1LF0RD_1LB1RE_1LA1RB_0LA0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RF_1RF0LD_1RB1LE_1RA1LB_0RA0LG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17828_13 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LE1RA_1LB0RE_1RF---_1LA0LC_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1RE1LA_1RB0LE_1LF---_1RA0RC_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17828_14 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RF1LD_0LE0LG_1LA0LE_1RB0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0LF1RD_0RE0RG_1RA0RE_1LB0LD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.
