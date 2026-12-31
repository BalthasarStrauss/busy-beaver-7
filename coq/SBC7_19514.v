(* SBC7_19514.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19514) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19514_00 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_0RD---_0LF1RG_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_0LD---_0RF1LG_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19514_01 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_0RD---_0LG1RG_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_0LD---_0RG1LG_0LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19514_02 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_0RD---_0LG1RG_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_0LD---_0RG1LG_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19514_03 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_0RD---_1LA1RG_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_0LD---_1RA1LG_0LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19514_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_0RD---_1LA1RG_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_0LD---_1RA1LG_0LF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19514_05 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_0RD---_1LA1RG_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_0LD---_1RA1LG_1RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19514_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_0RD---_1LA1RG_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_0LD---_1RA1LG_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19514_07 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_0RD---_1LA1RG_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_0LD---_1RA1LG_1LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19514_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_0RD0LG_1LA1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_0LD0RG_1RA1LD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19514_09 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_0RD1LG_1LA1RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_0LD1RG_1RA1LD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19514_10 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_1LA1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_1RA1LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19514_11 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_0RF---_0LA0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_0LF---_0RA0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19514_12 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_0RF---_0RB0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_0LF---_0LB0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19514_13 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_0RF---_0RG0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_0LF---_0LG0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19514_14 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_0RF---_1LG0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_0LF---_1RG0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
