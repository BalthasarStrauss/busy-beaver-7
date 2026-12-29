(* SBC7_3153.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3153) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3153_00 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA0RD_1RC1LB_1LF1LG_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA0LD_1LC1RB_1RF1RG_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3153_01 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA0RD_1RC1LB_1LF1LG_0RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA0LD_1LC1RB_1RF1RG_0LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3153_02 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA0RD_1RC1LB_1LF1LG_1LB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA0LD_1LC1RB_1RF1RG_1RB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3153_03 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA0RD_1RC1LF_1LF1LD_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA0LD_1LC1RF_1RF1RD_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3153_04 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA0RD_1RC1LF_1LF1LG_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA0LD_1LC1RF_1RF1RG_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3153_05 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA1RD_0RC0RG_---0LF_1RB1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA1LD_0LC0LG_---0RF_1LB1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3153_06 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA1RD_0RC0RG_---0LF_1RD1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA1LD_0LC0LG_---0RF_1LD1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_3153_07 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA1RD_0RC1LB_---0LF_1LD1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA1LD_0LC1RB_---0RF_1RD1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3153_08 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA1RD_0RC1LB_---0LF_1RB1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA1LD_0LC1RB_---0RF_1LB1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3153_09 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA1RD_0RC1LB_---0LF_1RD1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA1LD_0LC1RB_---0RF_1LD1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3153_10 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA1RD_0RC1RB_---0LF_1RB1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA1LD_0LC1LB_---0RF_1LB1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3153_11 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA1RD_0RC1RB_---0LF_1RD1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA1LD_0LC1LB_---0RF_1LD1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3153_12 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA1RD_0RC1RD_---0LF_1RD1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA1LD_0LC1LD_---0RF_1LD1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_3153_13 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RD0RB_1LA0RG_1RF1LB_1RC0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3153_14 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RE1RD_0RE---_1LF0RA_0LG0LC_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
