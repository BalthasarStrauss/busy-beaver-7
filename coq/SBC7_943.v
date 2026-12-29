(* SBC7_943.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 943) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_943_00 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_0RA0LD_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_943_01 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_0RA0LD_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_943_02 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_1LC0LD_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_943_03 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_1LC0LD_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_943_04 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_1LC0LD_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_943_05 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_1LC0LD_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_943_06 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_1LC0LD_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_943_07 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_1LC0LD_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_943_08 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0LB_1RE1LC_0RF0RE_0LA0RD_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_943_09 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0LB_1RE1LC_0RF0RE_0LA0RD_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_943_10 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0LB_1RE1LC_0RF0RE_0LA0RD_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_943_11 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0LB_1RE1LC_0RF0RE_0LA0RD_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_943_12 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0LB_1RE1LC_0RF0RE_0LA0RD_1LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_943_13 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0LB_1RE1LC_0RF0RE_1LA0RD_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_943_14 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0LB_1RE1LC_0RF0RE_1LA0RD_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.
