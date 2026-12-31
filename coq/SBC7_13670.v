(* SBC7_13670.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13670) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13670_00 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RA_1RE1LG_1LF0RG_---0LA_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_13670_01 : ~halts (TM_from_str "1RB0LD_0RC1LE_0RD0RA_1LE0LF_1LC0LA_1LG---_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_0LD0LA_1RE0RF_1RC0RA_1RG---_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E D [1] [1] [0;0;1] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_13670_02 : ~halts (TM_from_str "1RB0LD_0RC1LE_0RD0RA_1LE0LF_1LC0LA_1LG---_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_0LD0LA_1RE0RF_1RC0RA_1RG---_1LB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E D [1] [1] [0;0;1] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13670_03 : ~halts (TM_from_str "1RB0LD_0RC1LE_0RD0RE_1LE1RA_0LF0RG_0LG---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13670_04 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LC1LD_1LA0LG_0LF1RE_---0RA_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RC1RD_1RA0RG_0RF1LE_---0LA_0LD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13670_05 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LC1RA_0RF1RE_0LA0RG_1LE1LB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13670_06 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD0RC_0LE0RB_0RG1LF_0LA---_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD0LC_0RE0LB_0LG1RF_0RA---_1LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_13670_07 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD0RF_1LE0LG_1LB0LA_0RA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD0LF_1RE0RG_1RB0RA_0LA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [0;0;1] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001101 d1a=- *)
Lemma sbc7_13670_08 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD0RG_1LA---_1RF0LF_1RB0LC_0RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD0LG_1RA---_1LF0RF_1LB0RC_0LF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13670_09 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RB_0LE1LF_---1RC_0LG0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LB_0RE1RF_---1LC_0RG0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13670_10 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RB_0LE1LF_---1RC_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LB_0RE1RF_---1LC_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13670_11 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RB_0LE1LF_---1RC_0LG0LA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LB_0RE1RF_---1LC_0RG0RA_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_13670_12 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RD_1LB0RF_0LA---_0RG0RE_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LD_1RB0LF_0RA---_0LG0LE_0RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E D [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_13670_13 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RF_1LB0RA_0LF---_1RG0LB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LF_1RB0LA_0RF---_1LG0RB_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B F [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_13670_14 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RF_1LB0RA_0LF---_1RG0LB_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LF_1RB0LA_0RF---_1LG0RB_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B F [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.
