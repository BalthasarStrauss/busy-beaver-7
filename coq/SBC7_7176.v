(* SBC7_7176.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7176) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7176_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_1RE0LA_1RF0RC_0LB---_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7176_01 : ~halts (TM_from_str "1RB1LA_1RC1LE_0LD1RF_1LB0LA_---0LA_0RC0RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7176_02 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD0RA_1RE0LE_0LF0RG_1LB1LF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RE_0LD0LA_1LE0RE_0RF0LG_1RB1RF_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7176_03 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD1RD_1RE0RG_1RF0LA_0LE---_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7176_04 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD1RF_1RE1LD_0LD0LA_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7176_05 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD1RF_1RE1LD_1LD0LA_0RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_7176_06 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD0RF_1RG0LA_---0RF_1RG0LC_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_7176_07 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0LA_0LC1RF_0RD0LC_0RG0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7176_08 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_0LA---_0RC0LA_1RE0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7176_09 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_0LA---_1RG0LA_1RE0RG_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7176_10 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_0LA0RB_---0LA_0RC0RG_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7176_11 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_0LA0RB_---0LA_0RC0RG_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7176_12 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_0LA0RB_---0LA_0RC0RG_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7176_13 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_1LA---_0RC0LA_1RE0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7176_14 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_1LA---_0RC0LA_1RE0RG_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
