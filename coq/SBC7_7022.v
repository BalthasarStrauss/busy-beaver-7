(* SBC7_7022.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7022) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7022_00 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF0RF_0LG---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7022_01 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF1LB_0LG---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7022_02 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF1LC_0LG---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7022_03 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF1LD_0LE---_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7022_04 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF1LD_0LE---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7022_05 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF1LD_0LE---_1RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7022_06 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF1LD_0LG---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7022_07 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF1RB_0LG---_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7022_08 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF1RB_0LG---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7022_09 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF1RD_0LG---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7022_10 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF1RD_1LE---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7022_11 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LG_1RF1RF_0LG---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7022_12 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0RE_1RF---_0LG0LG_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7022_13 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE1LF_1LD0RF_1LA0RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7022_14 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE1LF_1LD1RF_1LA0RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
