(* SBC7_7383.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7383) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7383_00 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD1LG_0RE0RD_1LF0RA_0LA0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_1LD1RG_0LE0LD_1RF0LA_0RA0RF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_7383_01 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD1RE_1RF1RE_0RD1LG_1RB0RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_7383_02 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD1RE_1RF1RE_0RD1LG_1RB0RF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7383_03 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD---_1LB0RE_1RD0RB_1LG0LB_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD---_1RB0LE_1LD0LB_1RG0RB_1RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7383_04 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD---_1LB0RE_1RD1RB_1LG0LB_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD---_1RB0LE_1LD1LB_1RG0RB_1RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7383_05 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD---_1LF0RE_1RD0RB_1LG0LG_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD---_1RF0LE_1LD0LB_1RG0RG_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7383_06 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD---_1LF0RE_1RD1LC_1LG0LG_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD---_1RF0LE_1LD1RC_1RG0RG_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7383_07 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD---_1LF0RE_1RD1RB_1LG0LG_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD---_1RF0LE_1LD1LB_1RG0RG_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7383_08 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD---_1RE0RD_1LB0LG_1LE---_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD---_1LE0LD_1RB0RG_1RE---_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7383_09 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD---_1RE0RD_1LB1LG_1LE0LB_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD---_1LE0LD_1RB1RG_1RE0RB_1LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7383_10 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD---_1RE1RD_1LB0RD_1LG0RD_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD---_1LE1LD_1RB0LD_1RG0LD_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7383_11 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD0LG_1LF1RE_1RC0RB_0LB1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD0RG_1RF1LE_1LC0LB_0RB1RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7383_12 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD0RD_1LF1RE_1RC1RB_0LB1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD0LD_1RF1LE_1LC1LB_0RB1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7383_13 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD0RG_1LF1RE_1RC0RB_0LB1LD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD0LG_1RF1LE_1LC0LB_0RB1RD_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7383_14 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD1LF_1LC0RE_1RD1RE_1LB1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD1RF_1RC0LE_1LD1LE_1RB1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
