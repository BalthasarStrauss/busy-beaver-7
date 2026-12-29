(* SBC7_7021.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7021) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7021_00 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD1RG_1RG1LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7021_01 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_0RF0LA_1LC---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7021_02 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_0RF0LB_1LC---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7021_03 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_0RF0RB_1LC---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7021_04 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_0RF0RF_1LC---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7021_05 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_0RF1LB_1LC---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7021_06 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_0RF1LD_1LC---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7021_07 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_0RF1RB_1LC---_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7021_08 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_0RF1RB_1LC---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7021_09 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_0RF1RD_1LC---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7021_10 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_0RF1RF_1LC---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7021_11 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF0LA_0LG---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7021_12 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF0LB_0LG---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7021_13 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF0LB_1LE---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7021_14 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF0RB_0LG---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
