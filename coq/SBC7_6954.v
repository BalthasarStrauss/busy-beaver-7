(* SBC7_6954.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6954) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6954_00 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LD0RB_1RA0LG_1RF0RF_1RD1RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6954_01 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LD0RB_1RA0LG_1RF0RF_1RD1RE_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6954_02 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LD1LD_1RA0LG_1RF0RF_1RD1RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6954_03 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RA1LD_1RA0LF_0RD0RB_1LG1RE_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6954_04 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RA1LD_1RA0LF_1RD0RB_---1LG_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6954_05 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RA1LD_1RA0LF_1RD0RB_---1LG_1LB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6954_06 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RA1LD_1RA0LF_1RD0RB_---1LG_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6954_07 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RA1LD_1RA0LF_1RD0RB_---1LG_1LG1LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6954_08 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RB1LD_1RA0LG_1RF0RF_1RD1RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6954_09 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RF0LD_0RE1LA_0RB0LC_1RG---_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6954_10 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RF1LD_1RA0LG_1RD0RB_1RB1LE_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6954_11 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RF1LD_1RA0LG_1RD0RB_1RB1LG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6954_12 : ~halts (TM_from_str "1RB1LA_0LC1RF_---1LD_1RE0LC_1RB1LA_1RG0RG_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6954_13 : ~halts (TM_from_str "1RB1LA_0LC1RF_---1RD_0LD1LE_1RA0LC_1RG0RG_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6954_14 : ~halts (TM_from_str "1RB1LA_0LC1RF_0LB1LD_1LE0LC_1RA1RA_0RG0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
