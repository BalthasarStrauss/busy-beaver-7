(* SBC7_9846.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9846) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_9846_00 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA0RB_0LD0RA_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA0LB_0RD0LA_1RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9846_01 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA0RB_0LD0RA_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA0LB_0RD0LA_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_9846_02 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA0RB_0LD0RA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA0LB_0RD0LA_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9846_03 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA0RB_0LD0RA_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA0LB_0RD0LA_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9846_04 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA0RB_0LD0RA_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA0LB_0RD0LA_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9846_05 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA0RB_0LD0RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA0LB_0RD0LG_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_9846_06 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA0RB_0LD0RG_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA0LB_0RD0LG_1LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9846_07 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA0RB_0LD1LB_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA0LB_0RD1RB_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_9846_08 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA0RB_0LD1LB_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA0LB_0RD1RB_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9846_09 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA1RB_0LD0LD_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA1LB_0RD0RD_0LE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9846_10 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA1RB_0LD0LD_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA1LB_0RD0RD_0LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9846_11 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA1RB_0LD0LD_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA1LB_0RD0RD_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9846_12 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA1RB_0LD1LD_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA1LB_0RD1RD_0LE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9846_13 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RG_1LE---_0LA1RB_1RA0LD_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD0LG_1RE---_0RA1LB_1LA0RD_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9846_14 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD1LA_0LE0RF_1RB1LC_0LG0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD1RA_0RE0LF_1LB1RC_0RG0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
