(* SBC7_20383.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20383) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20383_00 : ~halts (TM_from_str "1RB1RG_1LC0LF_1LA0RD_0RE1RD_1LE1LB_1RG0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1RA0LD_0LE1LD_1RE1RB_1LG0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20383_01 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE1LD_0LB0RA_---0RA_0RG0RC_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE1RD_0RB0LA_---0LA_0LG0LC_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20383_02 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE1LD_0LB1RB_---0RA_0RG0RC_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE1RD_0RB1LB_---0LA_0LG0LC_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20383_03 : ~halts (TM_from_str "1RB1RG_1LC0LG_0RC0RD_0RE1RD_1LF1LB_0LA---_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RG_0LC0LD_0LE1LD_1RF1RB_0RA---_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20383_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LC_1RE0RB_1RF---_1RB0LG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20383_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LD_1LE1LA_1RF0LF_0LC1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RD0RD_1RE1RA_1LF0RF_0RC1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_20383_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LF0LD_0RE1LG_0LC---_1RA1LE_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RF0RD_0LE1RG_0RC---_1LA1RE_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_20383_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LG1RD_---0RE_0LF1RD_0RB0RB_1RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20383_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RD0LD_1LE1LA_1RE0LF_0LC1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LD0RD_1RE1RA_1LE0RF_0RC1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20383_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RD0LD_1LE1LG_0RF0LF_0LC1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LD0RD_1RE1RG_0LF0RF_0RC1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20383_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_1LE1LA_0RD0LF_0LC1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_1RE1RA_0LD0RF_0RC1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20383_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_1LE1LA_0LC1LC_0RD0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF0RD_1RE1RA_0RC1RC_0LD0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20383_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_1LE1LA_0LC1LC_0RD0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF0RD_1RE1RA_0RC1RC_0LD0RE_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20383_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_0LE1LD_1RF0LB_1RA---_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20383_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_1RB0LE_1LF0RD_1LD1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_1LB0RE_1RF0LD_1RD1LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A D F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
