(* SBC7_3452.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3452) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3452_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LE1LB_1RF1LD_0RC0RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3452_01 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LE1LF_1RB1LD_0RC0RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3452_02 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LE1LF_1RF1LD_0RC0RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3452_03 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LE1LG_1RB1LD_---0RG_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3452_04 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LE1RF_1RB1LD_---0RG_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3452_05 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0RA0LA_1RC0LB_---0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3452_06 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0RA0LA_1RC0LG_---0RG_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3452_07 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0RA0LA_1RC0RG_---0RG_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3452_08 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0RA0LA_1RC1LD_0RC0RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3452_09 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0RA0LA_1RC1LG_---0RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3452_10 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0RA0LA_1RC1RG_---0RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3452_11 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0RA0RB_1RF0LB_1LG0RD_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3452_12 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0RE0RG_0RC1LF_0LA0RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3452_13 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RB_0LA0RB_1RC---_0LG0RD_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LB_0RA0LB_1LC---_0RG0LD_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3452_14 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RB_0LE1RA_0RB1LF_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LB_0RE1LA_0LB1RF_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
