(* SBC7_12475.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12475) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12475_00 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_0LE1LG_1RD1LB_---0RD_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12475_01 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_0LE1LG_1RD1LB_---1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12475_02 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_0LE1LG_1RD1LB_---1RD_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12475_03 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_0RE1LG_0LE0LF_---1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12475_04 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_0RE1LG_0LF---_1LA1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12475_05 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_0RE1LG_1LF---_1LA1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12475_06 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_1LE1LG_0LE1RA_---1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12475_07 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_1LE1LG_0RE1LA_---1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12475_08 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_1LE1LG_1RB---_---1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12475_09 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_1LE1LG_1RB1RG_---1LB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12475_10 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_1LE1LG_1RB1RG_---1LB_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12475_11 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_1LE1LG_1RE0LF_---1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12475_12 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_1RE1LG_0LB---_0LB1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12475_13 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_1RE1LG_0LB---_1LB1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12475_14 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_1RE1LG_0LB---_1RD1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
