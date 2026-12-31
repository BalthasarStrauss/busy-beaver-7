(* SBC7_14953.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14953) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14953_00 : ~halts (TM_from_str "1RB0RE_1RC1LD_0RD0LG_1LE0RE_0LB1RF_0LA0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RD_0LD0RG_1RE0LE_0RB1LF_0RA0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14953_01 : ~halts (TM_from_str "1RB0RE_1RC1LD_0RD0LG_1LE1LF_0LB0LG_0RA---_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RD_0LD0RG_1RE1RF_0RB0RG_0LA---_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14953_02 : ~halts (TM_from_str "1RB0RE_1RC1LD_0RD1LG_1LE1LF_0LB1RF_0RA0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RD_0LD1RG_1RE1RF_0RB1LF_0LA0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=01111 d1a=01 *)
Lemma sbc7_14953_03 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LB0RA_1LG0LE_1RF1LB_1RG---_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [1] [0] [0;1;1;0;1] [0;1;1;1;1] [1;0;0;1;1] [0;1] [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14953_04 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LB0RE_0RG0RA_1RD1LF_0LG---_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14953_05 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LD---_0LA1RE_1LG1RF_0RG0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14953_06 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LD0RG_0RE1RA_0RC0LF_1LB0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14953_07 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LD0RG_0RE1RA_0RC0LF_1LB1LD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_14953_08 : ~halts (TM_from_str "1RB0RE_1RC1LD_1RD---_1LE0RF_0LB1LA_1RB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14953_09 : ~halts (TM_from_str "1RB0RE_1RC1LE_0RD1LA_1LC0RE_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RE_0LD1RA_1RC0LE_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14953_10 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD---_0LB1RA_0LF0RG_0RC0LD_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD---_0RB1LA_0RF0LG_0LC0RD_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14953_11 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD0LG_---1RA_1LF1LB_0LB0RC_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD0RG_---1LA_1RF1RB_0RB0LC_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14953_12 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD0LG_---1RA_1LF1RC_0LB0RC_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD0RG_---1LA_1RF1LC_0RB0LC_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14953_13 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD1LA_0LB1RA_0LF1RC_0RC0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD1RA_0RB1LA_0RF1LC_0LC0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14953_14 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD1LA_0LF1RA_1LF1RC_0LB0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD1RA_0RF1LA_1RF1LC_0RB0LG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
