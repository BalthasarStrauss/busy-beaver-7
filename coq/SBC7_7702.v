(* SBC7_7702.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7702) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=111011 d1=011011 d1a=01 *)
Lemma sbc7_7702_00 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD---_1LB1LE_1RF0RG_1RC0RE_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD---_1RB1RE_1LF0LG_1LC0LE_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_7702_01 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0LG_1LB1LE_1RF0RC_1RB0RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD0RG_1RB1RE_1LF0LC_1LB0LE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_7702_02 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0RB_1LA0RE_1RF0RG_1RA1RE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_7702_03 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0RB_1LA0RE_1RF0RG_1RA1RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_7702_04 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0RB_1LA0RE_1RF1RG_1RA1RE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_7702_05 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0RB_1LA0RE_1RF1RG_1RA1RE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=11111 *)
Lemma sbc7_7702_06 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0RD_1LB0LE_1RF0RE_0RG---_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD0LD_1RB0RE_1LF0LE_0LG---_0LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_7702_07 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0RE_0LB1RE_1LE1RF_---0RG_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD0LE_0RB1LE_1RE1LF_---0LG_0LC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_7702_08 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0RE_0LB1RE_1LE1RF_---0RG_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD0LE_0RB1LE_1RE1LF_---0LG_0LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_7702_09 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0RG_1LA0RE_1RF1RG_1RA1RE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7702_10 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RF_1LB1LE_1RA---_1RB0RG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LF_1RB1RE_1LA---_1LB0LG_1LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7702_11 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RF_1LB1LE_1RA---_1RB0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LF_1RB1RE_1LA---_1LB0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7702_12 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RF_1LB1LE_1RA0LF_0RG0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LF_1RB1RE_1LA0RF_0LG0LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7702_13 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RF_1LB1LE_1RA0RC_0RG0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LF_1RB1RE_1LA0LC_0LG0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7702_14 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RF_1LB1LE_1RA0RC_1RG0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LF_1RB1RE_1LA0LC_1LG0LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.
