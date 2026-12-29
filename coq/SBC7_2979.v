(* SBC7_2979.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2979) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2979_00 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RD_0LE0RC_1LA0RF_0RG---_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2979_01 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_---0LC_0RF0RC_0LG0RG_0LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2979_02 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_---0LC_1LF0RC_1RC0RG_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2979_03 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_---0LC_1LF0RC_1RC0RG_0LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2979_04 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_---0LC_1LF0RC_1RC0RG_0LG1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2979_05 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LA1LA_1RF0RC_0RG---_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2979_06 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LA1LA_1RF0RC_0RG---_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2979_07 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LA1LA_1RF0RC_0RG---_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2979_08 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LA1LA_1RF0RC_0RG---_1RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2979_09 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LA1LA_1RF0RC_0RG---_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2979_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LD1LA_0RF0RC_0RG---_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2979_11 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LD1LA_0RF0RC_0RG---_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2979_12 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LD1LA_0RF0RC_0RG---_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2979_13 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LD1LA_0RF0RC_0RG---_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2979_14 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LD1LA_0RF0RC_0RG---_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
