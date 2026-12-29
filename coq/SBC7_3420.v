(* SBC7_3420.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3420) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3420_00 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1LF_1LA---_1RE1LA_1RG0RG_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3420_01 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_0LB---_0RF1LG_1LG1RA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3420_02 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_0LB---_0RF1LG_1LG1RA_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3420_03 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_0LC---_0RF1LG_1LG1RA_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_3420_04 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RE_1LA0LB_0LD0RF_1RF0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3420_05 : ~halts (TM_from_str "1RB0LE_0RC1LC_0RD---_1LE0RE_0LF1RG_1RC1LD_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RC_0LD---_1RE0LE_0RF1LG_1LC1RD_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010010 d1=110010 d1a=1 *)
Lemma sbc7_3420_06 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD0RE_1RC0LF_1LC0RA_1LG1LF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010010 d1=110010 d1a=1 *)
Lemma sbc7_3420_07 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD0RE_1RC0LG_1RF0RA_0LB---_1LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3420_08 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RA_1LB1LF_---1RB_1LG0LA_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD1LA_1RB1RF_---1LB_1RG0RA_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3420_09 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RA_1LB1LF_---1RB_1LG1LA_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD1LA_1RB1RF_---1LB_1RG1RA_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=101 *)
Lemma sbc7_3420_10 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RD_0LA0RF_1LA0LB_1RG---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3420_11 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD0LF_1LA1RB_1LC---_0LG0RB_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3420_12 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD0LF_1LA1RB_1LC---_1LG0RB_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3420_13 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD1RG_0RE0RA_1LD0LF_1LA---_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3420_14 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD1RG_1LA0LF_1LD0RA_0LA0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RC_1LD1LG_1RA0RF_1RD0LA_0RA0LF_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
