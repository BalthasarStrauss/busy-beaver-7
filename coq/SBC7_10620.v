(* SBC7_10620.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10620) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10620_00 : ~halts (TM_from_str "1RB1RB_0LC0RF_1RD1LB_0RE1LG_1RA1RC_---0LA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10620_01 : ~halts (TM_from_str "1RB1RB_0LC0RF_1RD1LB_0RE1LG_1RA1RC_---0LA_0RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10620_02 : ~halts (TM_from_str "1RB1RB_0LC0RF_1RD1RC_0LE---_0RA1LF_1RG0LB_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10620_03 : ~halts (TM_from_str "1RB1RB_0LC0RF_1RD1RC_0LE---_0RA1LF_1RG0LB_1LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10620_04 : ~halts (TM_from_str "1RB1RB_0LC0RF_1RF0LD_0RE0LD_1LB1RG_0RE---_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10620_05 : ~halts (TM_from_str "1RB1RB_0LC0RF_1RF0LD_0RE0LF_1LB1RG_0RE---_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10620_06 : ~halts (TM_from_str "1RB1RB_0LC0RF_1RF0LD_0RE1RB_1LB1RG_0RE---_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10620_07 : ~halts (TM_from_str "1RB1RB_0LC0RG_---1LD_1LE0RF_1RF0LD_0RC0RA_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10620_08 : ~halts (TM_from_str "1RB1RB_0LC0RG_0RD0LB_1LE1RF_0LF0RA_1RC1LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10620_09 : ~halts (TM_from_str "1RB1RB_0LC0RG_0RG0LD_0LE---_0RF1LB_1LA1LB_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LG_0LG0RD_0RE---_0LF1RB_1RA1RB_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10620_10 : ~halts (TM_from_str "1RB1RB_0LC0RG_0RG0LD_0LE---_0RF1LB_1LA1RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LG_0LG0RD_0RE---_0LF1RB_1RA1LF_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10620_11 : ~halts (TM_from_str "1RB1RB_0LC0RG_0RG0LD_0LE---_1RF1LB_1LA0RD_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LG_0LG0RD_0RE---_1LF1RB_1RA0LD_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10620_12 : ~halts (TM_from_str "1RB1RB_0LC0RG_0RG0LD_0LE---_1RF1LB_1LA0RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LG_0LG0RD_0RE---_1LF1RB_1RA0LF_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10620_13 : ~halts (TM_from_str "1RB1RB_0LC0RG_0RG0LD_0LE---_1RF1LB_1LA1LB_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LG_0LG0RD_0RE---_1LF1RB_1RA1RB_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10620_14 : ~halts (TM_from_str "1RB1RB_0LC0RG_0RG0LD_0LE---_1RF1LB_1LA1LC_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LG_0LG0RD_0RE---_1LF1RB_1RA1RC_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
