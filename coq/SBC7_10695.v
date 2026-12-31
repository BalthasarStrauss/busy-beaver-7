(* SBC7_10695.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10695) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10695_00 : ~halts (TM_from_str "1RB1RB_1LC1RB_0LE1RD_1LE0RB_---1LF_0LG0RE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LB_0RE1LD_1RE0LB_---1RF_0RG0LE_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10695_01 : ~halts (TM_from_str "1RB1RB_1LC1RB_1RA0RD_---0RE_1RF0LF_0LG0RC_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10695_02 : ~halts (TM_from_str "1RB1RB_1LC1RC_0LF0RD_---1RE_1LF0RA_1LG0LE_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0RF0LD_---1LE_1RF0LA_1RG0RE_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_10695_03 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0LC1LE_0LF0RB_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0RC1RE_0RF0LB_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_10695_04 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0LC1LE_0LF0RD_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0RC1RE_0RF0LD_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_10695_05 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0LC1LE_0LG0LF_0RE---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0RC1RE_0RG0RF_0LE---_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10695_06 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1LA---_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1RA---_0RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10695_07 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1LA---_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1RA---_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10695_08 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1LA---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1RA---_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10695_09 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1RC---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1LC---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10695_10 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1RC---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1LC---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10695_11 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1RC---_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1LC---_1RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10695_12 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1RC---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1LC---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10695_13 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1RC---_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1LC---_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_10695_14 : ~halts (TM_from_str "1RB1RB_1LC1RC_0RA1LD_0LC1LE_1RD0LF_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LC_0LA1RD_0RC1RE_1LD0RF_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
