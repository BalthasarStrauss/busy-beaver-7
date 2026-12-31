(* SBC7_17794.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17794) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17794_00 : ~halts (TM_from_str "1RB0LF_0RC1LE_0RD0RE_1LE---_1LF0LA_1LG0RE_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_0LD0LE_1RE---_1RF0RA_1RG0LE_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0010 d1a=1 *)
Lemma sbc7_17794_01 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RF_1LB1LE_0LF0LG_0RA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD1LF_1RB1RE_0RF0RG_0LA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B F [0] [1] [1;0] [1] [0;0;1;1] [0;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17794_02 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0LB_1LB1LF_0LB1LG_---1RA_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD0RB_1RB1RF_0RB1RG_---1LA_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17794_03 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD---_1LE1RB_0LA0LE_1RA0LG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1LD---_1RE1LB_0RA0RE_1LA0RG_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17794_04 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RA_1LE0LG_0LF1LE_1RB0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LA_1RE0RG_0RF1RE_1LB0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17794_05 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RA_1LE1LG_0LF1LE_1RB0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LA_1RE1RG_0RF1RE_1LB0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17794_06 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RB_0LE1LG_---1LA_1LG0LD_1RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LB_0RE1RG_---1RA_1RG0RD_1LC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17794_07 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RB_0LE1RB_---1LA_1LG0LD_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LB_0RE1LB_---1RA_1RG0RD_1LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17794_08 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RA_1RB---_1LF1RE_1LG1LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LA_1LB---_1RF1LE_1RG1RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17794_09 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_0RA0LE_1LA0RA_0LD1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_0LA0RE_1RA0LA_0RD1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17794_10 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_0RA0LE_1LA0RF_0LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_0LA0RE_1RA0LF_0RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17794_11 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_0RA0LE_1LA0RF_0LD0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_0LA0RE_1RA0LF_0RD0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17794_12 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RF1LD_0LE1LG_1LF0RC_1LB1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RB_1LF1RD_0RE1RG_1RF0LC_1RB1LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17794_13 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LA0RD_0RA1RE_1LA1RG_1LB---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RC_0RA0LD_0LA1LE_1RA1LG_1RB---_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17794_14 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LA0RD_0RG1RE_1LA1RB_1LB---_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RC_0RA0LD_0LG1LE_1RA1LB_1RB---_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
