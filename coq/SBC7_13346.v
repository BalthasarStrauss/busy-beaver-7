(* SBC7_13346.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13346) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13346_00 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1RF1RG_0RC1RF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13346_01 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1RF1RG_0RC1RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13346_02 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LA1RC_1RF1RG_0RC1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_13346_03 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_1LG0LA_0RF0LB_0RC0RF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13346_04 : ~halts (TM_from_str "1RB0LB_1RC0LG_0RD---_1LE0RG_0LF1RA_1RC1LD_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RG_0LD---_1RE0LG_0RF1LA_1LC1RD_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13346_05 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0LE_---0LA_0RG0RF_1RA---_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13346_06 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0LE_0RE0LA_1RC0RF_1RA---_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13346_07 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0LE_1RB0LA_0RG0RF_1RD---_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13346_08 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0LE_1RG0LA_---0RF_1RD0RG_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13346_09 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0RE_---0LA_1RF0RA_1RA0RB_0LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13346_10 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1LA_0LE1LD_1RF0LC_1RB0LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RG_1RD1RA_0RE1RD_1LF0RC_1LB0RC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13346_11 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1LA_0LE1LD_1RF0LC_1RB1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RG_1RD1RA_0RE1RD_1LF0RC_1LB1LB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13346_12 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1LE_---0LA_0RG0RF_---1RA_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13346_13 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1LE_1RB0LA_0RG0RF_---1RD_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13346_14 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1LE_1RG0LA_---0RF_0RG1RD_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
