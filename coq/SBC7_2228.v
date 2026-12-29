(* SBC7_2228.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2228) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2228_00 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LG_1RD1LE_1RB1LE_1RA0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2228_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LG_1RE---_1RB1LE_1RA0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2228_02 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LG_1RE0LF_1RD1LE_1RA0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2228_03 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LG_1RE1RF_1RD1LE_1RA0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2228_04 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LA_1RE---_1RB1LE_0RG0RB_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_2228_05 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LA_1RE0LA_0RB1LD_0RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_2228_06 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LA_1RE0LA_0RB1LD_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2228_07 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LA_1RE0RE_1RA1RD_0LG---_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_2228_08 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LE_1RE0RD_0RG0LB_0RC---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2228_09 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LD1LE_1RB1LE_1RA0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2228_10 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LD1RE_1RB1LE_1RA0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2228_11 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LE---_1RB1LE_1RA0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2228_12 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LE0LA_1RB1LE_1RA0RB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2228_13 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LE0LE_1RB1LE_1RA0RB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2228_14 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LE0LF_1RD1LE_1RA0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
