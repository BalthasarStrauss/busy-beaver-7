(* SBC7_14509.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14509) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14509_00 : ~halts (TM_from_str "1RB0RA_1LC1LF_0RB0LD_1LE---_1RB0LG_1LE1RA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_0LB0RD_1RE---_1LB0RG_1RE1LA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14509_01 : ~halts (TM_from_str "1RB0RA_1LC1LF_0RE0LD_1LB1LG_1RA1LA_0LE0LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_0LE0RD_1RB1RG_1LA1RA_0RE0RC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B E [0] [1] [0;0] [1] [0;0;1;1] [0;1;1;1] [0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14509_02 : ~halts (TM_from_str "1RB0RA_1LC1LF_0RE0LD_1LE1RF_1RA0LG_---0LC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_0LE0RD_1RE1LF_1LA0RG_---0RC_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14509_03 : ~halts (TM_from_str "1RB0RA_1LC1LF_0RE0LD_1LE1RF_1RA0LG_---0LC_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_0LE0RD_1RE1LF_1LA0RG_---0RC_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14509_04 : ~halts (TM_from_str "1RB0RA_1LC1LF_0RF0LD_1LE---_1RB0LG_1LD1RA_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_0LF0RD_1RE---_1LB0RG_1RD1LA_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1011 d1a=101 *)
Lemma sbc7_14509_05 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LD0LB_1RE---_0LA0RF_0RG1RG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14509_06 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LE0LD_1LE---_1RA1LG_0LG1RF_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_1RE0RD_1RE---_1LA1RG_0RG1LF_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14509_07 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RA0LD_1LE0RF_1LF0LG_0LB0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_1LA0RD_1RE0LF_1RF0RG_0RB0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14509_08 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RB0LD_1LE0RA_0RB0LG_1LC1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_1LB0RD_1RE0LA_0LB0RG_1RC1LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14509_09 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RB0LD_1LE0RF_1LC0LG_0RA1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_1LB0RD_1RE0LF_1RC0RG_0LA1LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14509_10 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LE0LD_1LB0LC_0LF0RA_0RG---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0RE0RD_1RB0RC_0RF0LA_0LG---_1LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14509_11 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LE0LD_1LB0LC_0LF0RA_0RG---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0RE0RD_1RB0RC_0RF0LA_0LG---_1LC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14509_12 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LE0LD_1LB0LC_1LF0RA_0RA---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0RE0RD_1RB0RC_1RF0LA_0LA---_1LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14509_13 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LE0LD_1LB0LC_1LF0RA_1LA---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0RE0RD_1RB0RC_1RF0LA_1RA---_1LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14509_14 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LE0LD_1LB0LC_1LF0RA_1LA---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0RE0RD_1RB0RC_1RF0LA_1RA---_1LC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
