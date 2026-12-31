(* SBC7_16577.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16577) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16577_00 : ~halts (TM_from_str "1RB1LG_1RC1LF_0LD---_1LB0RE_1RD1LE_1LG0LA_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0RD---_1RB0LE_1LD1RE_1RG0RA_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16577_01 : ~halts (TM_from_str "1RB1LG_1RC1LF_0LD0LD_0LB1RE_0RF0LA_1LD0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0RD0RD_0RB1LE_0LF0RA_1RD0LD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_16577_02 : ~halts (TM_from_str "1RB1LG_1RC1LF_0LD0RE_1LB0LC_0RF---_1LG1RA_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0RD0LE_1RB0RC_0LF---_1RG1LA_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16577_03 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD---_1LE0RE_0LB1LC_0LG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD---_1RE0LE_0RB1RC_0RG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16577_04 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LE_1LE0RE_0LB1LA_0LC1RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0RE_1RE0LE_0RB1RA_0RC1LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16577_05 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LE_1LE0RE_0LB1LA_1RA0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0RE_1RE0LE_0RB1RA_1LA0LD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16577_06 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC0RA_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC0LA_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16577_07 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD1RE_1LE1RC_0LB---_0LG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD1LE_1RE1LC_0RB---_0RG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_16577_08 : ~halts (TM_from_str "1RB1LG_1RC1RB_0RD0RF_1LC0LE_1LD1LA_0RB0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16577_09 : ~halts (TM_from_str "1RB1LG_1RC1RC_0RD0RE_0LE---_1LF0RB_1RA0LG_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16577_10 : ~halts (TM_from_str "1RB1LG_1RC1RC_1RD1RD_0RE0RG_1LF0RC_0RA0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16577_11 : ~halts (TM_from_str "1RB1LG_1RC1RD_0RD---_1LE1RF_0LB0RF_1RA0LD_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16577_12 : ~halts (TM_from_str "1RB1LG_1RC1RD_0RD---_1LE1RG_0LB0RF_0RD0LD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16577_13 : ~halts (TM_from_str "1RB1LG_1RC1RD_0RD0LC_1LE1RF_0LB1RC_1RA---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16577_14 : ~halts (TM_from_str "1RB1LG_1RC1RD_0RD0LD_1LE1RF_0LB0RC_1RA---_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
