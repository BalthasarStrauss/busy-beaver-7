(* SBC7_16812.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16812) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16812_00 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RG1RD_1RE0RG_1RF0LB_0LE---_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16812_01 : ~halts (TM_from_str "1RB1RD_0LC1LC_0LD1LC_1RE0LE_0RA0LF_0RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16812_02 : ~halts (TM_from_str "1RB1RD_0LC1LD_---1LA_0RG0LE_1RF0LF_0RA0LB_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16812_03 : ~halts (TM_from_str "1RB1RD_0LC1LD_0RE1LA_1RF0LC_0LD0RF_0RG---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16812_04 : ~halts (TM_from_str "1RB1RD_0LC1LD_0RE1LA_1RF0LC_0LD0RF_0RG---_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16812_05 : ~halts (TM_from_str "1RB1RD_0LC1LD_0RF0LD_1LE0RC_1RF1LA_0LD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16812_06 : ~halts (TM_from_str "1RB1RD_0LC1LD_1LE1LA_1RC0RA_1LF0LE_0LA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RD_1RE1RA_1LC0LA_1RF0RE_0RA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16812_07 : ~halts (TM_from_str "1RB1RD_0LC1LD_1LE1RD_0RE0LF_0LF0RG_1RG1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16812_08 : ~halts (TM_from_str "1RB1RD_0LC1LD_1RE1LA_0RG0LC_0RF---_1LA1RD_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16812_09 : ~halts (TM_from_str "1RB1RD_0LC1LD_1RE1LA_1RF0LC_0RA---_1RC1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16812_10 : ~halts (TM_from_str "1RB1RD_0LC1LD_1RF1LA_1LC0RE_0RF0LD_0LD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=0101 *)
Lemma sbc7_16812_11 : ~halts (TM_from_str "1RB1RD_0LC1LE_0LD1LB_1RE0RG_0RA1RF_0RB0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [0;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_16812_12 : ~halts (TM_from_str "1RB1RD_0LC1LG_1RF1LD_1LE1RE_0LC0LG_0RA---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RG_1LF1RD_1RE1LE_0RC0RG_0LA---_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16812_13 : ~halts (TM_from_str "1RB1RD_0LC1RB_0LD1LC_1RE0LE_0RA0LF_0RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1100 d1a=1 *)
Lemma sbc7_16812_14 : ~halts (TM_from_str "1RB1RD_0LC1RB_0LF0LD_0RE0RF_1LC0LE_1RG1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1LB_0RF0RD_0LE0LF_1RC0RE_1LG1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [1;0] [0] [1;0;1;0] [1;1;0;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
