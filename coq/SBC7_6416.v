(* SBC7_6416.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6416) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6416_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_0RG0RE_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6416_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_0RG0RE_1LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6416_02 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_0RG0RE_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6416_03 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1LG0LG_0RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6416_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1LG0RE_0LG1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6416_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1LG0RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6416_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1LG0RE_0RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6416_07 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1LG0RE_1LG1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6416_08 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1LG0RE_1RG1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6416_09 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1RA0LG_0RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6416_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1RA0RG_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6416_11 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1RA1LG_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6416_12 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1RA1RG_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6416_13 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1RA1RG_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6416_14 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1RG0RE_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
