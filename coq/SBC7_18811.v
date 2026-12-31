(* SBC7_18811.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18811) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18811_00 : ~halts (TM_from_str "1RB0RA_0RC1RF_0LD1RG_1LE1RB_1RA1LC_0RE0RE_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18811_01 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LD1RE_0LE1RA_1RB0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18811_02 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD---_1LE---_1RA1LF_1RE0LB_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18811_03 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD---_1LE1RG_1RA1LF_0LD0LD_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18811_04 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD---_1LE0LG_1RB0LF_1LD0RA_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1LD---_1RE0RG_1LB0RF_1RD0LA_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_18811_05 : ~halts (TM_from_str "1RB0RA_1LC---_1RD0LD_0LE1RG_1RF0LG_1RC1RB_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G G F [0] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18811_06 : ~halts (TM_from_str "1RB0RA_1LC0LD_---0LD_1LE1RF_1RC0LG_0RA0LC_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RD_---0RD_1RE1LF_1LC0RG_0LA0RC_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18811_07 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RG1RD_1LF0RE_1RD1RC_---1LB_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D E [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18811_08 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LF0LD_1RA0LG_1LD1RF_0RD---_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18811_09 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RA0LD_1LB1LF_0LG1RF_0RA---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LA0RD_1RB1RF_0RG1LF_0LA---_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18811_10 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RB0LD_1LB0LG_0LC1RF_0RA---_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LB0RD_1RB0RG_0RC1LF_0LA---_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18811_11 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RB0LD_1LB1LF_0LG1RF_0RA---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LB0RD_1RB1RF_0RG1LF_0LA---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18811_12 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RB0LD_1LB1LG_0LC1RF_0RA---_0RG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LB0RD_1RB1RG_0RC1LF_0LA---_0LG1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18811_13 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RE0LD_1LB1LF_0LC1RF_0RA0LG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1LE0RD_1RB1RF_0RC1LF_0LA0RG_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18811_14 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LE0LD_1LB---_0RA0RG_0LC1RE_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_0RE0RD_1RB---_0LA0LG_0RC1LE_1LE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
