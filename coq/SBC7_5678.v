(* SBC7_5678.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5678) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5678_00 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD1RE_0RC0LA_1RF1RD_0LG---_0RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5678_01 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD---_0LE0RG_1RG1LB_1RE1LF_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5678_02 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD---_0RE1RA_1LA0RF_0LG1LG_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5678_03 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD---_0RE1RA_1LA0RF_1RA1LG_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5678_04 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD---_0RE1RA_1LA1RE_---1LG_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5678_05 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD---_0RE1RA_1LA1RF_1LA1LG_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5678_06 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD1LC_0LE1RA_0LG1LB_---1LE_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5678_07 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD1LC_0LE1RA_0LG1LB_---1LE_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5678_08 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD1LC_0LE1RA_0LG1LB_---1LE_0RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5678_09 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD1LC_0LE1RA_0LG1LB_---1LE_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5678_10 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD1LC_0LE1RA_0RC1LF_1LG1LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5678_11 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD1LC_0LE1RA_0RG1LB_---1LE_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5678_12 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD1LC_0LE1RA_1RC1LB_---1LG_1LE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5678_13 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD1LC_0LE1RA_1RC1LF_1LG1LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5678_14 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD1LC_0LE1RA_1RG1LB_---1LE_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
