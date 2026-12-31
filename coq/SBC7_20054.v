(* SBC7_20054.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20054) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20054_00 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_1LF0LF_1RB0RA_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_1RF0RF_1LB0LA_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20054_01 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC0RE_0RF0LA_---1LA_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC0LE_0LF0RA_---1RA_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20054_02 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC0RE_1RF0LA_---1LA_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC0LE_1LF0RA_---1RA_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20054_03 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LE---_0RF0LB_1LE1LA_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RE---_0LF0RB_1RE1RA_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20054_04 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LF0LD_1RE0LC_0LD---_1RB0LA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RF0RD_1LE0RC_0RD---_1LB0RA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20054_05 : ~halts (TM_from_str "1RB1RB_1LC0RG_1RE0LD_0LB1RB_---1RF_1RA0RC_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20054_06 : ~halts (TM_from_str "1RB1RB_1LC1LD_1LE0LD_0LC1RG_1LF0LA_0RA0RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RD_1RE0RD_0RC1LG_1RF0RA_0LA0LD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20054_07 : ~halts (TM_from_str "1RB1RB_1LC1LD_1LE0LD_0LC1RG_1LF0LE_0RA0RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RD_1RE0RD_0RC1LG_1RF0RE_0LA0LD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20054_08 : ~halts (TM_from_str "1RB1RB_1LC1LD_1LE1LD_0LC1RG_1LF0LA_0RA0RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RD_1RE1RD_0RC1LG_1RF0RA_0LA0LD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20054_09 : ~halts (TM_from_str "1RB1RB_1LC1LD_1LE1LD_0LC1RG_1LF0LE_0RA0RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RD_1RE1RD_0RC1LG_1RF0RE_0LA0LD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_20054_10 : ~halts (TM_from_str "1RB1RB_1LC1LG_0RD1LB_0RE1LD_0LA0LF_1RC0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RG_0LD1RB_0LE1RD_0RA0RF_1LC0RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20054_11 : ~halts (TM_from_str "1RB1RB_1LC1RB_0LD1LD_0LE0LC_0LF0RF_1RG---_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG---_0LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20054_12 : ~halts (TM_from_str "1RB1RB_1LC1RB_0LE1RD_0LF0RB_0RG1LD_1LA1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LB_0RE1LD_0RF0LB_0LG1RD_1RA1RE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20054_13 : ~halts (TM_from_str "1RB1RB_1LC1RB_1RD0LB_0LA1RE_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_20054_14 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1LA---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1RA---_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.
