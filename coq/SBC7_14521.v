(* SBC7_14521.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14521) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14521_00 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA1LD_1RE0LB_1LE0RF_---0LA_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14521_01 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA1LD_1RE0LB_1RB0RF_---0LE_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14521_02 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA1RD_---1LE_1LC1LF_1RE0LB_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14521_03 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA1RD_---1LE_1LE1LF_1RE0LB_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14521_04 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA1RD_---1LE_1LF1LF_1RE0LB_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14521_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RB0LD_1LE---_1LF1LF_0LB0LF_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1LB0RD_1RE---_1RF1RF_0RB0RF_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [1] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14521_06 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RG0LD_1LE---_1RF0LF_0LC1RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1LG0RD_1RE---_1LF0RF_0RC1LG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14521_07 : ~halts (TM_from_str "1RB0RA_1RC---_0RD0RG_1LC0LE_1LF0LB_1RA0LD_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A G [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14521_08 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0LE_1RA0LE_1LF1LF_0RG1RF_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14521_09 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0RA_0LA0LE_1LC0LF_1LE0LG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_1RD0LA_0RA0RE_1RC0RF_1RE0RG_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_14521_10 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RF_1LE0LD_1LF0LC_1RG0RA_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14521_11 : ~halts (TM_from_str "1RB0RA_1RC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14521_12 : ~halts (TM_from_str "1RB0RA_1RC---_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14521_13 : ~halts (TM_from_str "1RB0RA_1RC---_1RD0RD_1LE0LG_1RD1LF_1LG0LE_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_1LD0LD_1RE0RG_1LD1RF_1RG0RE_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14521_14 : ~halts (TM_from_str "1RB0RA_1RC0LB_0RD1RE_0LE1RF_1LB0RC_0RE1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
