(* SBC7_7194.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7194) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7194_00 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LE_1LD1RF_1RA---_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7194_01 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LE_1LD1RF_1RB---_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7194_02 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LF_0LD---_1LD1LA_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7194_03 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LF_0LD---_1LD1LA_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7194_04 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LF_0LD---_1LD1LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101 d1=111 d1a=11 *)
Lemma sbc7_7194_05 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LF_0LD---_1LD1LA_1RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101 d1=111 d1a=11 *)
Lemma sbc7_7194_06 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LF_0LD---_1LD1RA_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7194_07 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LF_1LD---_1LD1LA_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7194_08 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LF_1LD---_1LD1LA_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=111 d1a=111 *)
Lemma sbc7_7194_09 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LF_1LD---_1LD1LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] [1;1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7194_10 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RB_1RE0LF_1LD---_1LD1LA_1RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7194_11 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RC_0LE0LB_0LF1RA_---1LE_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7194_12 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RD_0LE0RB_0LF1RA_---1LE_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7194_13 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RF_0RE0LA_1LE0LD_---0LE_1RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7194_14 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RF_1LE0RC_0LF---_0LC1LA_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
