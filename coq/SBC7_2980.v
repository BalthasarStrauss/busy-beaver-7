(* SBC7_2980.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2980) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2980_00 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LD1LA_0RF0RC_0RG---_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2980_01 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LD1LA_0RF0RC_0RG---_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2980_02 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LD1LA_0RF0RC_0RG---_1RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2980_03 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LD1LA_0RF0RC_1RC0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2980_04 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LD1LA_0RF0RC_1RC0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2980_05 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LD1LA_0RF0RC_1RC0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2980_06 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LD1LA_0RF0RC_1RC0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2980_07 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LD1LA_0RF0RC_1RC1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2980_08 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LD1LA_0RF0RC_1RC1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2980_09 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_0LG1LA_1RF0RC_0RG---_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2980_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_1RG1LA_0RF0RC_1RC0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2980_11 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RE_1RG1LA_0RF0RC_1RC1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2980_12 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RF_0LD0RE_0LC---_0RG0RC_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2980_13 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LC1RD_0LE0RC_1LA0RF_0RG---_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2980_14 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LC1RD_0LE0RC_1LA0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
