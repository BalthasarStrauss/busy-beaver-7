(* SBC7_15021.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15021) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15021_00 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_1LF0RE_1RA1RA_0RD---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15021_01 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_1LF0RE_1RA1RA_0RD---_1LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15021_02 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LB_---0RE_1RF1RA_1RB0RD_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15021_03 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE0LD_1LE0LF_0RF0RF_0RA0LB_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15021_04 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE0LD_1LE1RE_0RF1LG_0RA0LB_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15021_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_---0LD_1LE1LE_1LA0LG_0LE0RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_---0RD_1RE1RE_1RA0RG_0RE0LB_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15021_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LA0LD_1LE0LC_1LA1LG_1RB1LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RA0RD_1RE0RC_1RA1RG_1LB1RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15021_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LA0LD_1LE1LD_1LA0LG_1RB1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RA0RD_1RE1RD_1RA0RG_1LB1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15021_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LA0LD_1LE1LD_1LF0LG_1RB1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RA0RD_1RE1RD_1RF0RG_1LB1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15021_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LB0LD_1LE1RC_1LF0LG_1RB0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RB0RD_1RE1LC_1RF0RG_1LB0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15021_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LD_1LE0RC_1LF0LG_1RB0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RD_1RE0LC_1RF0RG_1LB0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_15021_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD1LC_1LE0LG_1LA0LE_0RE0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD1RC_1RE0RG_1RA0RE_0LE0RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_15021_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD1LC_1LE1LG_1LA0LE_0RE0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD1RC_1RE1RG_1RA0RE_0LE0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15021_13 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0LD_1LC0RF_1RE1RA_0LA1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15021_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0LD_1LC1RB_1RE1RA_0LA1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.
