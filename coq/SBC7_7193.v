(* SBC7_7193.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7193) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7193_00 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0LF_0LE0RB_0LF1RA_---1LE_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7193_01 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0LF_0LE0RB_0LF1RA_---1LE_1LG1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7193_02 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0LF_1LE0RB_0LF1LA_---1LE_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7193_03 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0LF_1LE0RB_0LF1LA_---1LE_1LG1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7193_04 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0LF_1LE0RB_0LF1RA_---1LE_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101 d1=111 d1a=11 *)
Lemma sbc7_7193_05 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0LF_1LE0RB_0LF1RA_---1LE_1LG1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7193_06 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0LF_1RE0RB_0LF1LA_---1LE_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7193_07 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0LF_1RE0RB_0LF1LA_---1LE_1LG1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7193_08 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LE_1LD0RF_0LG---_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7193_09 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LE_1LD0RF_1LG---_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7193_10 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LE_1LD1RF_0LA---_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7193_11 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LE_1LD1RF_0LA---_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7193_12 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LE_1LD1RF_0LA---_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7193_13 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LE_1LD1RF_0RA---_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7193_14 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LE_1LD1RF_1LA---_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.
