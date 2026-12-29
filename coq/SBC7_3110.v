(* SBC7_3110.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3110) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_3110_00 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LF1RD_0RE---_1LC0RA_1LG1LF_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_3110_01 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LF1RD_0RE1RG_1LC0RA_1LD1LF_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3110_02 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_0RF0LD_1LB0RC_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_0LF0RD_1RB0LC_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3110_03 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_0RF0LD_1LB0RC_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_0LF0RD_1RB0LC_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3110_04 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_0RF0LD_1LB1RB_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_0LF0RD_1RB1LB_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3110_05 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_0RF0RF_1LB0RC_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_0LF0LF_1RB0LC_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_3110_06 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_0RF0RF_1LB0RC_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_0LF0LF_1RB0LC_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3110_07 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_0RF0RF_1LB0RC_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_0LF0LF_1RB0LC_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_3110_08 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_0RF0RF_1LB0RC_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_0LF0LF_1RB0LC_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3110_09 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_0RF0RF_1LB1RB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_0LF0LF_1RB1LB_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_3110_10 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_0RF0RF_1LB1RB_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_0LF0LF_1RB1LB_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3110_11 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_0RF0RF_1LB1RB_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_0LF0LF_1RB1LB_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_3110_12 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_0RF0RF_1LB1RB_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_0LF0LF_1RB1LB_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_3110_13 : ~halts (TM_from_str "1RB0LE_0LC0RD_0RC1LA_1RA0RF_0LF1LG_1LC0RA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3110_14 : ~halts (TM_from_str "1RB0LE_0LC0RD_0RD1LB_1LE1RC_0LF1RG_1RC1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0LD1RB_1RE1LC_0RF1LG_1LC1RD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
