(* SBC7_7139.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7139) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7139_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1RA0RF_0RF0RB_0RG0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7139_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1RA0RF_0RF0RB_0RG0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7139_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1RA0RF_0RF0RB_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7139_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1RA0RF_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7139_04 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1RA0RF_0RF0RB_1RG0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7139_05 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1RA0RG_0RF0RB_0RD0LB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7139_06 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1RA0RG_0RF0RB_0RD0LB_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7139_07 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1RA1LG_0RF0RB_0LD0LB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7139_08 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD1LD_1RA0RG_0RF0RB_0LB---_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7139_09 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RG1LD_1LA0LB_0RF0RB_1RA1RC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7139_10 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LA0LD_1LC0LG_1RF0RB_1RB1RD_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7139_11 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LA0LD_1LC1LG_1RF0RB_1RB1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7139_12 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LA1LD_0RB1LF_1RF0RC_1RG0LD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7139_13 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0LB_0RA---_0RF0RA_0RG0LB_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7139_14 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0LB_0RA---_0RF0RA_0RG0LG_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
