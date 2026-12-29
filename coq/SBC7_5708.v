(* SBC7_5708.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5708) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5708_00 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LC1LD_0LF0LE_1LD1RE_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5708_01 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1LD_0LF0LE_1LD1RE_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5708_02 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RC_0LF0LE_1LD1RE_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5708_03 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA0LE_0LF0LE_1LD1RE_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=011101 d1a=- *)
Lemma sbc7_5708_04 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA0RA_---1LE_0LF0LC_0LC1RG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA0LA_---1RE_0RF0RC_0RC1LG_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5708_05 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA1LD_0LF0LE_1LD1RE_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5708_06 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA1RC_0LF0LE_1LD1RE_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_5708_07 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD0RD_1RA0LE_0LG1LA_1RB---_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_5708_08 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD0RD_1RA0LE_0LG1LA_1RB---_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5708_09 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_0LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5708_10 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_0LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5708_11 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_0LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5708_12 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5708_13 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5708_14 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
