(* SBC7_6115.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6115) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6115_00 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LG0LD_0LE---_1LF1LB_0RG1RD_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LA_1RG0RD_0RE---_1RF1RB_0LG1LD_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6115_01 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LG0LD_0LE---_1RF1LB_0RG1LB_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LA_1RG0RD_0RE---_1LF1RB_0LG1RB_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6115_02 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LG0LD_0LE---_1RF1LB_0RG1RD_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LA_1RG0RD_0RE---_1LF1RB_0LG1LD_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6115_03 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_0LF1RC_0RG---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6115_04 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0RG---_0LD1LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6115_05 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0RG---_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6115_06 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0RG---_1LB1LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6115_07 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0RG---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6115_08 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0RG---_1LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6115_09 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0RG---_1LD1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6115_10 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_1LG---_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6115_11 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE1LB_1LB1RC_0RE0LG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6115_12 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE1LB_1LB1RC_0RE1LG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6115_13 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE1LB_1LB1RC_0RE1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6115_14 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE1LB_1LB1RG_0RE---_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
