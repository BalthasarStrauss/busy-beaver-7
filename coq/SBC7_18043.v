(* SBC7_18043.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18043) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18043_00 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD---_0RA0RA_1LF1RG_1LA0LF_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD---_0LA0LA_1RF1LG_1RA0RF_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18043_01 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RE_1LA0LD_1LD1RF_0LF0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LE_1RA0RD_1RD1LF_0RF0LG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18043_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LC_1RE0LC_0RA0RA_0RG1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18043_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RD_1LA0RF_0LA1RD_1RG0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_18043_04 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0LG_1RE0LB_1LF1RG_1LC1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E D [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_18043_05 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RD_1RE0LB_1LF1RG_1LB1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E D [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18043_06 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD0RG_1LB---_1LB1RF_0RA0RB_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18043_07 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD---_1LE1LF_0LB0LF_0RG0LA_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD---_1RE1RF_0RB0RF_0LG0RA_1LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18043_08 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD---_1LE1LF_0LB1RF_0RG0LA_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD---_1RE1RF_0RB1LF_0LG0RA_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18043_09 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0LF_0LB1RC_0RG---_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0RF_0RB1LC_0LG---_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18043_10 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RE_0LB0LF_0RG---_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LE_0RB0RF_0LG---_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18043_11 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RE_0LB1LF_0RG---_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LE_0RB1RF_0LG---_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18043_12 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RF_0LB0LG_0LB0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LF_0RB0RG_0RB0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18043_13 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RF_0LB0LG_0LB0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LF_0RB0RG_0RB0LF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18043_14 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE1LF_0LB1RC_0RG---_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE1RF_0RB1LC_0LG---_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
