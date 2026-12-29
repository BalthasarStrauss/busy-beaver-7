(* SBC7_4132.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4132) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4132_00 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RA_0LE0RF_1RF0LF_0RG1RD_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4132_01 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RA_0LE0RF_1RF1LD_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4132_02 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RA_0LE0RF_1RF1RG_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4132_03 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1LE0RA_0LA1RG_1LC0LD_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4132_04 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1RE0RA_0LA0LA_0RG0LG_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4132_05 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1RE0RA_0LA0LA_0RG0LG_1LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4132_06 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1RE0RA_0LA0LA_0RG0LG_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4132_07 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1RE0RA_0LA0LA_1RG0LG_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4132_08 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1RE0RA_0LA0LA_1RG0LG_1LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4132_09 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1RE0RA_0LA0LA_1RG0LG_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4132_10 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1RE0RA_0LA0LE_0RG0LG_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4132_11 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1RE0RA_0LA0LG_0RG1LD_1LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4132_12 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1RE0RA_0LA0LG_0RG1LD_1LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4132_13 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RE_1LE0RF_1RA0RC_0LG1LG_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4132_14 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RE_1LE0RF_1RA0RC_1RE1LG_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
