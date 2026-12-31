(* SBC7_12480.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12480) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12480_00 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_1LE1RG_0RE1RB_---1LB_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12480_01 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_1LE1RG_1LB1RE_---1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12480_02 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_1RE1LE_0LB1RA_---1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12480_03 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_1RE1LE_1LB1RA_---1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12480_04 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_1RE1RG_0LB---_---1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12480_05 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_1RE1RG_0LE0LF_---1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12480_06 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_1RE1RG_0RF---_1LA1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12480_07 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_1RE1RG_1LB---_---1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12480_08 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_1RE1RG_1LE0LF_---1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12480_09 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_1RE1RG_1LE1RF_---1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12480_10 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_1RE1RG_1RF---_0LF1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=111111 d1a=11 *)
Lemma sbc7_12480_11 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RA_0LE---_1RE1LB_0LE1LE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12480_12 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RA_0LE0RA_---1LB_1LB1LF_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12480_13 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RA_1LE0RA_---0RB_1LB1LF_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12480_14 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RE_1LE0RB_1RA0LB_1LE1LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
