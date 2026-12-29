(* SBC7_3514.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3514) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3514_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RA_1LA0LB_1LF0RA_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LA_1RA0RB_1RF0LA_0RA0RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3514_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RA_1LA0LB_1LF1LB_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LA_1RA0RB_1RF1RB_0RA0RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3514_02 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RA_1LA0LB_1LF1LG_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LA_1RA0RB_1RF1RG_0RA0RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3514_03 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RA_1LA0LF_1LD1LF_0LA0RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LA_1RA0RF_1RD1RF_0RA0LF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3514_04 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RA_1LA0LF_1LD1LF_0LA1RB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LA_1RA0RF_1RD1RF_0RA1LB_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3514_05 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RA_1LA1LB_1LF0RA_0LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LA_1RA1RB_1RF0LA_0RA0RF_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3514_06 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RA_1LA1LB_1LF1LB_0LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LA_1RA1RB_1RF1RB_0RA0RF_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3514_07 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RB_0RE0RA_1LD0LF_1LA---_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3514_08 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RB_0RE0RA_1LD0LF_1LA---_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3514_09 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RB_0RE0RA_1LD0LF_1LA---_1LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_3514_10 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RB_0RE0RA_1LD0LF_1LA---_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3514_11 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RB_1LE1RA_1RD0LF_0LA0LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3514_12 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RB_1LE1RA_1RD0LF_0LA0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3514_13 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RC_1LA0LF_1LD1LF_0LA1RB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LC_1RA0RF_1RD1RF_0RA1LB_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3514_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RC_1LA0LF_1LD1LF_0LA1RB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LC_1RA0RF_1RD1RF_0RA1LB_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
