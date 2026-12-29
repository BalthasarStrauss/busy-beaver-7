(* SBC7_7018.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7018) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7018_00 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_0RE0LG_1LF0RF_0LG---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7018_01 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_0RE0LG_1LF0RF_1RG---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7018_02 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_0RE0LG_1RF1LF_0LG---_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7018_03 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_0RE0RE_1RF---_0LG0LG_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7018_04 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_0RE1RE_1RF---_0LG0LG_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7018_05 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1LE1RG_0RC0LF_1RB1LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7018_06 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LE_1RF1LD_0RG---_1LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7018_07 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LE_1RF1LD_0RG---_1LD1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7018_08 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LE_1RF1LD_1RG---_0LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7018_09 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LE_1RF1LD_1RG---_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7018_10 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_0LD0RG_1RB1LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7018_11 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_0LD1RG_1RB1LD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7018_12 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_0LE0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7018_13 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_0RC1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7018_14 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_0RC1LD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
