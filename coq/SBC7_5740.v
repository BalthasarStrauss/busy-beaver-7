(* SBC7_5740.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5740) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_5740_00 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD1LD_1RA0LF_0RD0RA_1LC0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_5740_01 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD1LD_1RA0LF_0RD0RA_1LC1LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_5740_02 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD1LD_1RA0LF_0RD0RA_1LC1LG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5740_03 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD1RD_1LE0LG_1RB0LF_0RB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_1RD1LD_1RE0RG_1LB0RF_0LB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5740_04 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD1RD_1LE0LG_1RB0LF_0RB0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_1RD1LD_1RE0RG_1LB0RF_0LB0LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5740_05 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LE0RD_1LB0LB_0RF0LG_---1LA_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_1RE0LD_1RB0RB_0LF0RG_---1RA_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5740_06 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LE0RD_1LB0LB_0RF0LG_---1LA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_1RE0LD_1RB0RB_0LF0RG_---1RA_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5740_07 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LE0RD_1LB0LB_1RB0LF_1LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_1RE0LD_1RB0RB_1LB0RF_1RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5740_08 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LE0RD_1LB0LB_1RF0LG_---0RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_1RE0LD_1RB0RB_1LF0RG_---0LA_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_5740_09 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LF1LD_0RA---_1LB0RF_0LG0LF_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_1RF1RD_0LA---_1RB0LF_0RG0RF_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0110 d1=0101 d1a=0101 *)
Lemma sbc7_5740_10 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LF1LD_0RA---_1LB1RD_0LG0LF_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_1RF1RD_0LA---_1RB1LD_0RG0RF_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5740_11 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LF1RD_1RE0LG_0RC1LB_0LD---_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5740_12 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LF1RD_1RE0LG_0RC1LB_0LD---_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5740_13 : ~halts (TM_from_str "1RB0RE_0LC0RA_1RB1RD_1LE0LG_1RB0LF_1LD0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_1LB1LD_1RE0RG_1LB0RF_1RD0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5740_14 : ~halts (TM_from_str "1RB0RE_0LC0RA_1RD0LD_0RE0LB_1LB1RF_0RG---_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
