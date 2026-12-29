(* SBC7_3754.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3754) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_3754_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_1RB0LA_0LC1LA_0RB---_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_3754_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_1RB0LA_0LC1LA_0RB---_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3754_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LF_---1LE_1LG1LF_1LA0LG_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1RF_---1RE_1RG1RF_1RA0RG_0LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3754_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LF_0LG1LE_1LC0LA_0LA0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1RF_0RG1RE_1RC0RA_0RA0LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3754_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LF_0LG1LE_1LC0LA_1RD0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1RF_0RG1RE_1RC0RA_1LD0LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_3754_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RA_0LG0LA_1LA1LD_0RC---_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0011 d1a=11 *)
Lemma sbc7_3754_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RA_0LG0LA_1RC1LD_0RC---_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0101 d1a=- *)
Lemma sbc7_3754_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RA_1LG0LA_1LA1LD_0RC0RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3754_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RD_---1LE_1LG1LF_1LA0LG_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1LD_---1RE_1RG1RF_1RA0RG_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3754_09 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RD_---1LE_1LG1LF_1LA0LG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1LD_---1RE_1RG1RF_1RA0RG_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_3754_10 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RD_0RB0LE_0LG1LA_1RC---_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_3754_11 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RD_0RB0LE_0LG1LA_1RC---_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3754_12 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RD_0RB0LE_1LF1LA_1RC1RG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3754_13 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RF_0RE0LA_1LD1RE_1RG---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3754_14 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RG_---0LE_1LF1LA_1RC1RD_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
