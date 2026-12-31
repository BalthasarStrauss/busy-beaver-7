(* SBC7_14253.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14253) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14253_00 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_---0RA_0LG1RC_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_---0LA_0RG1LC_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14253_01 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_---0RA_0LG1RG_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_---0LA_0RG1LG_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14253_02 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_---0RF_0LG0RA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_---0LF_0RG0LA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14253_03 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_---0RF_0LG0RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_---0LF_0RG0LD_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14253_04 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_---0RF_0LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_---0LF_0RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14253_05 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_---0RF_0LG1RC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_---0LF_0RG1LC_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14253_06 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_1RB0RA_0LG---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_1LB0LA_0RG---_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14253_07 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_1RB0RA_0LG---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_1LB0LA_0RG---_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14253_08 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_1RB0RE_0LG---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_1LB0LE_0RG---_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14253_09 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_1RB0RE_0LG---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_1LB0LE_0RG---_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14253_10 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA1LE_---0RF_0LG0RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA1RE_---0LF_0RG0LD_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14253_11 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LF0RD_0LE1LD_1LA---_0LG0RA_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RF0LD_0RE1RD_1RA---_0RG0LA_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14253_12 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LF0RD_0LE1LD_1LA---_0LG0RF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RF0LD_0RE1RD_1RA---_0RG0LF_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14253_13 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LG1LD_0RE---_1LA0RA_1RD0LC_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RG1RD_0LE---_1RA0LA_1LD0RC_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14253_14 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RE0LD_1LE1RD_1RF0RA_0LG1RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
