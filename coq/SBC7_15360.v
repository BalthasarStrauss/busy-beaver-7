(* SBC7_15360.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15360) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15360_00 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LD0RA_1LE1LF_1RC1RC_1LG---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LB_0RD0LA_1RE1RF_1LC1LC_1RG---_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15360_01 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LD0RA_1LE1LF_1RC1RC_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LB_0RD0LA_1RE1RF_1LC1LC_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_15360_02 : ~halts (TM_from_str "1RB1LB_1LC0RB_0RG1RD_1LE0LD_0LF0RA_1RA---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B C [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15360_03 : ~halts (TM_from_str "1RB1LB_1LC0RC_0LD0RC_1RE1LF_0RB0LC_0LE1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15360_04 : ~halts (TM_from_str "1RB1LB_1LC0RC_0LD0RC_1RE1LF_0RB0LG_0LE0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LC_0RD0LC_1LE1RF_0LB0RG_0RE0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15360_05 : ~halts (TM_from_str "1RB1LB_1LC0RC_0LD0RC_1RE1LF_0RB0LG_0LE1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LC_0RD0LC_1LE1RF_0LB0RG_0RE1LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15360_06 : ~halts (TM_from_str "1RB1LB_1LC0RC_0LE0LD_0RE---_1RF1LG_0RB0LC_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LC_0RE0RD_0LE---_1LF1RG_0LB0RC_0RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15360_07 : ~halts (TM_from_str "1RB1LB_1LC0RC_0LE1LD_0RB0LG_1RD1LF_0LD1RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LC_0RE1RD_0LB0RG_1LD1RF_0RD1LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_15360_08 : ~halts (TM_from_str "1RB1LB_1LC0RC_0RD1RD_0RF0LE_0LA1RC_1LG1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [1] [0] [1;0;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_15360_09 : ~halts (TM_from_str "1RB1LB_1LC0RC_0RE1RD_0LA0RE_0RF0LD_1LG1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [1] [0] [1;0;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15360_10 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD0RA_0LE0LB_0LF1RG_1LG---_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD0LA_0RE0RB_0RF1LG_1RG---_0LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15360_11 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD0RA_0LE0LB_1LF0RG_1RA---_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD0LA_0RE0RB_1RF0LG_1LA---_1LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15360_12 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LD1LC_0LE0LB_1LF0RG_1RA---_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RD1RC_0RE0RB_1RF0LG_1LA---_1LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15360_13 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LE0LD_1LA---_1RF0LB_0RG0RA_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RE0RD_1RA---_1LF0RB_0LG0LA_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15360_14 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LE0LD_1LC0LG_1LA0RF_1RE1LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RE0RD_1RC0RG_1RA0LF_1LE1RF_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
