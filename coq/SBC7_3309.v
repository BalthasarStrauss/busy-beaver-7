(* SBC7_3309.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3309) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3309_00 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RG_1RA0RB_---1LF_1RC1LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3309_01 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1LA_1RC---_1RB1LF_0LB1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD1RA_1LC---_1LB1RF_0RB1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3309_02 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1LA_1RC---_1RB1LF_0LB1LD_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD1RA_1LC---_1LB1RF_0RB1RD_0RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3309_03 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA0RF_0RF0LE_0LB0RB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3309_04 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA0RF_0RF1LD_1LD0RB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3309_05 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA0RF_0RF1LD_1LD0RB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3309_06 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA0RF_0RF1RD_0LB0RB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3309_07 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA0RF_0RF1RD_1LD0RB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3309_08 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA0RF_0RF1RD_1LD0RB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3309_09 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA0RF_1RC0LE_0RB0LB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3309_10 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA0RF_1RC1LD_0RB0LB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3309_11 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA0RF_1RC1LD_0RB1LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3309_12 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA0RF_1RC1RD_0RB0LB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3309_13 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA0RF_1RC1RD_0RB0LB_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3309_14 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA0RF_1RC1RD_0RB1LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
