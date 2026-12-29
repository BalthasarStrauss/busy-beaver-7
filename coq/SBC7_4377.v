(* SBC7_4377.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4377) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4377_00 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RD_0RE0LF_1RC1LE_1LA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LD_0LE0RF_1LC1RE_1RA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_4377_01 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RE_0RD1LE_0LF1RB_1RB1LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LE_0LD1RE_0RF1LB_1LB1RC_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_4377_02 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RF_0LE1LF_1RB1LC_0LE1RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LF_0RE1RF_1LB1RC_0RE1LB_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4377_03 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RF_0LE1RF_0RF1LC_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LF_0RE1LF_0LF1RC_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4377_04 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RF_0LE1RF_1RB1LC_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LF_0RE1LF_1LB1RC_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4377_05 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD1RB_0RE---_1LF1RD_0LB1RD_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD1LB_0LE---_1RF1LD_0RB1LD_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4377_06 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD1RE_0LE---_0RF0LB_0LA0RB_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4377_07 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD1RE_0LE---_0RF0LB_0LA0RB_1LD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4377_08 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD---_1RE0LE_1RF0RB_1LA0LB_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4377_09 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD---_1RE0RC_1RF0RB_1LA0LB_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_4377_10 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD---_1RE0RD_1RF0LB_1LA0RB_1RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_4377_11 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD---_1RE0RD_1RF0LB_1LF0RB_1RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4377_12 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD1LA_0RE---_1LF0RF_0LC0RD_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1LD1RA_0LE---_1RF0LF_0RC0LD_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4377_13 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD1LC_1LE0RB_1LB0LF_0LE---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1LD1RC_1RE0LB_1RB0RF_0RE---_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4377_14 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD1LC_1LE0RB_1LB1LF_0RA---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1LD1RC_1RE0LB_1RB1RF_0LA---_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
