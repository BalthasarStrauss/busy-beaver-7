(* SBC7_13538.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13538) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13538_00 : ~halts (TM_from_str "1RB0LC_1LC1LE_1RB0LD_1LB1LA_---0RF_0RG1RF_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_1LB0RD_1RB1RA_---0LF_0LG1LF_1RG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13538_01 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LD0LD_1RE1LG_1RB---_0LD0RF_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RD0RD_1LE1RG_1LB---_0RD0LF_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13538_02 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LD1LB_1RE1LG_0RB0LG_1RE---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RD1RB_1LE1RG_0LB0RG_1LE---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13538_03 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE0RD_---1LC_1RA1LF_0LA0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE0LD_---1RC_1LA1RF_0RA0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13538_04 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE0RD_---1LC_1RA1LG_0LE0RF_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE0LD_---1RC_1LA1RG_0RE0LF_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13538_05 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE0RD_---1LC_1RA1LG_0LE0RF_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE0LD_---1RC_1LA1RG_0RE0LF_0RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13538_06 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE0RD_---1LC_1RA1LG_0LE0RF_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE0LD_---1RC_1LA1RG_0RE0LF_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13538_07 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE0RD_---1LC_1RA1LG_0LE0RF_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE0LD_---1RC_1LA1RG_0RE0LF_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13538_08 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE0RD_---1LC_1RA1LG_0LE0RF_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE0LD_---1RC_1LA1RG_0RE0LF_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13538_09 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE0RD_0RG1LB_1RF0LB_1RA---_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE0LD_0LG1RB_1LF0RB_1LA---_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13538_10 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE0RD_0RG1LB_1RF0LB_1RA---_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE0LD_0LG1RB_1LF0RB_1LA---_0LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13538_11 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE1RD_0RB0LA_0RD1LB_0LG0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE1LD_0LB0RA_0LD1RB_0RG0LF_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13538_12 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE1RD_0RB0LA_0RF1LB_0LG0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE1LD_0LB0RA_0LF1RB_0RG0LF_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13538_13 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE1RD_0RB0LA_1RA1LB_0LG0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE1LD_0LB0RA_1LA1RB_0RG0LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13538_14 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE1RD_0RB0LA_1RA1LB_0LG0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE1LD_0LB0RA_1LA1RB_0RG0LF_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
