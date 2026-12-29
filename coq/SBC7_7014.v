(* SBC7_7014.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7014) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7014_00 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_0LE---_1LA1LB_1LE0RA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7014_01 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_0LE---_1RA0LF_1LE0RA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7014_02 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_0LE---_1RA0LF_1LE1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7014_03 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_0LE---_1RA1LB_1LE0RA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7014_04 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_0RE1LA_0LF---_1LC0RA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7014_05 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_0RE1LA_1LB---_1LC0RA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7014_06 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_1LE---_1RB0LE_1LA0LB_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 1%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7014_07 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_1LE---_1RB0LE_1LA0RD_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 1%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7014_08 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_1LE---_1RB0LE_1LA0RF_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 1%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7014_09 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_1LE---_1RB0LE_1LA1RC_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 1%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7014_10 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_1LE0RA_---0LF_1LD0RB_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7014_11 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_1LE0RA_1LA0LF_0RG---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7014_12 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_1LE0RA_1LA0LF_1LE---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7014_13 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_1LE0RA_1RA0LF_1LE---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7014_14 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD1LA_1LE1RC_---1LF_0LD0LG_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
