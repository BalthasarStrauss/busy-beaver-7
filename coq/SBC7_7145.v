(* SBC7_7145.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7145) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7145_00 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE1RD_1LA1RE_0RD0LA_0RG0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7145_01 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE1RD_1LA1RE_0RD0LA_1RG0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7145_02 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE1RD_1LB1RE_0RD0LA_0RG0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7145_03 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE1RD_1LB1RE_0RD0LA_0RG0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7145_04 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE1RD_1LB1RE_0RD0LA_1RG0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7145_05 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LG0LD_1RE1LC_1LA---_1RC0RB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7145_06 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LG0LD_1RE1LC_1LA1RF_1RC0RE_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7145_07 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LG0LD_1RE1LC_1LE1LA_1RC0RB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7145_08 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LG0LD_1RE1LC_1LE1RA_1RC0RB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7145_09 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LG0LD_1RE1LC_1RA---_1RC0RB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7145_10 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LG0LD_1RE1LC_1RA1RF_1RC0RB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7145_11 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LG0LD_1RE1LC_1RE1LA_1RC0RB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7145_12 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RA0LD_0LE0RG_1LC0RF_1RG---_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7145_13 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RA0LD_0LE0RG_1LC0RF_1RG---_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7145_14 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RA0LD_1LE1LC_1RE1RC_0RG---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.
