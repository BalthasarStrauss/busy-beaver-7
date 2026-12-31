(* SBC7_17960.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17960) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17960_00 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RE_0LA1RE_1RG1LF_0RD1LG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_17960_01 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RG_0LF0LE_1LC0LD_0RB0RF_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LG_0RF0RE_1RC0RD_0LB0LF_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_17960_02 : ~halts (TM_from_str "1RB0LC_1RC0LD_1RD0RG_1LE1RA_0LG0LF_1LD0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RD_1LD0LG_1RE1LA_0RG0RF_1RD0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17960_03 : ~halts (TM_from_str "1RB0LC_1RC0RC_0LD1RG_1RG1LE_1LC1LF_0RB---_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LC_0RD1LG_1LG1RE_1RC1RF_0LB---_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17960_04 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD0RE_1LA0LE_0RG1LF_1RC---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD0LE_1RA0RE_0LG1RF_1LC---_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17960_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LB_0LA1LE_0LA0LB_---0RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1RB_0RA1RE_0RA0RB_---0LG_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_17960_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RG_0LF0LE_1LC0LD_0RB---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1LG_0RF0RE_1RC0RD_0LB---_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17960_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LB_0LA0LE_0RC1LF_1RG---_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1RB_0RA0RE_0LC1RF_1LG---_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17960_08 : ~halts (TM_from_str "1RB0LC_1RC1LD_0LB---_1LE0RE_0LG1RF_0RD0LA_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0RB---_1RE0LE_0RG1LF_0LD0RA_1LF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17960_09 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD0LF_1LE0RE_0LB0RF_0LB1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD0RF_1RE0LE_0RB0LF_0RB1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17960_10 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD0LF_1LE0RF_0LB1RA_0LB0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD0RF_1RE0LF_0RB1LA_0RB0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17960_11 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD0LG_1LE0RF_0LB1RA_0LB0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD0RG_1RE0LF_0RB1LA_0RB0LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17960_12 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD0LG_1LE0RF_0LB1RA_0LB0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD0RG_1RE0LF_0RB1LA_0RB0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17960_13 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD0LG_1LE0RF_0LB1RA_0LB0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD0RG_1RE0LF_0RB1LA_0RB0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17960_14 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD1LG_1LE0RF_0RE1LF_0LB1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD1RG_1RE0LF_0LE1RF_0RB1LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
