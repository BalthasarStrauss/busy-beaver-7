(* SBC7_19846.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19846) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19846_00 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_1LE1LA_1RC1RE_0LC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_1RE1RA_1LC1LE_0RC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19846_01 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_1LE1LA_1RC1RE_0RC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_1RE1RA_1LC1LE_0LC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19846_02 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_1RB1LA_1RC1RE_0LA0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_1LB1RA_1LC1LE_0RA0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19846_03 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_1RB1LA_1RC1RE_0LC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_1LB1RA_1LC1LE_0RC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19846_04 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_1RB1LA_1RC1RE_0RC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_1LB1RA_1LC1LE_0LC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19846_05 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_1RC1LA_1RC1RE_0LC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_1LC1RA_1LC1LE_0RC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19846_06 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_1RC1LA_1RC1RE_0RC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_1LC1RA_1LC1LE_0LC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19846_07 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_1RE1LA_1RC1RE_0LC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_1LE1RA_1LC1LE_0RC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19846_08 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LF1RD_1RE0LE_0RC1RG_0LD0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_19846_09 : ~halts (TM_from_str "1RB1LF_0LC0RF_1LD1RC_0LE0LB_0RA0RG_1RE0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D E [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_19846_10 : ~halts (TM_from_str "1RB1LF_0LC0RF_1LD1RC_0LE0LB_0RA0RG_1RE1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D E [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19846_11 : ~halts (TM_from_str "1RB1LF_0LC0RG_---1RD_1LE0LB_1RF0LD_0RF0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19846_12 : ~halts (TM_from_str "1RB1LF_0LC0RG_---1RD_1LE0LB_1RF0LD_0RF0RA_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19846_13 : ~halts (TM_from_str "1RB1LF_0LC0RG_---1RD_1LE0LB_1RF0LD_1RB0RF_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19846_14 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LA1RD_0RE0LG_1LC0RC_0LD0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LG_0RA1LD_0LE0RG_1RC0LC_0RD0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
