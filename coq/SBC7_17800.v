(* SBC7_17800.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17800) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17800_00 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RC_1RB1LE_0RA0LD_0LG---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LC_1LB1RE_0LA0RD_0RG---_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_17800_01 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD---_0RA1LE_1LA1LC_0LE0LE_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD---_0LA1RE_1RA1RC_0RE0RE_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_17800_02 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD---_0RA1LE_1LA1LC_0LE0RC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD---_0LA1RE_1RA1RC_0RE0LC_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17800_03 : ~halts (TM_from_str "1RB0LF_1RC1LA_0LD0RG_0LA0RE_1LF0LD_1RB0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0RD0LG_0RA0LE_1RF0RD_1LB0RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17800_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_0LD0LE_1LA1LA_1LG1RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_0RD0RE_1RA1RA_1RG1LC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E F [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17800_05 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RD_1LE1RB_0LA0LA_1LA1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD0LD_1RE1LB_0RA0RA_1RA1RD_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F A [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17800_06 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RB_0LA1RE_---1LA_1LG1LB_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD0LB_0RA1LE_---1RA_1RG1RB_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat B G A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17800_07 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0LE0LE_1LA1LC_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0RE0RE_1RA1RC_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17800_08 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0LE0LE_1LA1LC_0LD1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0RE0RE_1RA1RC_0RD1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17800_09 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0RF0LE_1LA1LC_0LD1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0LF0RE_1RA1RC_0RD1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17800_10 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RG_0LA1LE_1LF1LA_0LC0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LG_0RA1RE_1RF1RA_0RC0RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17800_11 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1RC_1LE1LE_0RA0LD_0LG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1LC_1RE1RE_0LA0RD_0RG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17800_12 : ~halts (TM_from_str "1RB0LG_0LB0LC_1LD1LE_0RE0RF_1LG1RF_0RD0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0RC_1RD1RE_0LE0LF_1RG1LF_0LD0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17800_13 : ~halts (TM_from_str "1RB0LG_0LC0LE_0RF1LD_0LE0LF_1LA0RC_1RE1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_0LF1RD_0RE0RF_1RA0LC_1LE1RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17800_14 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LB0RD_1RC1LB_1LF0LA_1RC1LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1RB0LD_1LC1RB_1RF0RA_1LC1RA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
