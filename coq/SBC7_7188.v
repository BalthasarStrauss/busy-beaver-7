(* SBC7_7188.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7188) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7188_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0RD1LE_1RA0LC_0RG0RB_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7188_01 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0RD1LE_1RA0LC_0RG0RB_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7188_02 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0RD1LE_1RA1LF_0RG0RB_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7188_03 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0RE1LE_1RA1LF_0RG0RB_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7188_04 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_1RA0LE_---1LD_1RG0RG_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7188_05 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_1RE1LE_1RA1LF_0RG0RB_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7188_06 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD1LA_1RB1LE_0LG0LD_1RE0RB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7188_07 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD1LA_1RB1LE_0LG0LD_1RE0RB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7188_08 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD---_0RE0RB_0LF0LF_1LG1RD_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7188_09 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD---_0RE0RB_0LF0LF_1LG1RD_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7188_10 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD---_0RE0RB_0LF0RG_1LG1RD_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7188_11 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD---_0RE0RB_0LF0RG_1LG1RD_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7188_12 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD---_0RE0RB_1LD0LF_1LG1RD_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7188_13 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD---_0RE0RB_1LD0LF_1LG1RD_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7188_14 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD---_1RE1RC_1RF0LA_0LE0RG_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
