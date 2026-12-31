(* SBC7_11396.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11396) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11396_00 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LE_1LE1RF_0LB0RG_0RA1LA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11396_01 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LE_1LE1RF_0LB0RG_0RA1LC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11396_02 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LE_1LE1RF_0LB0RG_0RA1RC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11396_03 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LE_1LE1RF_0LB0RG_0RA1RD_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11396_04 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LE_1LE1RF_0LB0RG_0RA1RE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11396_05 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LE_1LE1RF_0LB1RG_0RA0RC_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_11396_06 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LA1RE_0LC1LD_0RB0RF_1LG0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_11396_07 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LA1RE_0LC1LD_0RB0RF_1RE0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11396_08 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD0RA_0LE1RE_---0LF_1LG0RC_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_11396_09 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD0RA_0RF0LE_1LB0LC_0LB1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_11396_10 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD0RA_0RF0LE_1LB1RF_0LB1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_11396_11 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD0RA_0RG0LE_1LB1LF_0RB---_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11396_12 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD0RA_1RG0LE_---0LF_1LD1RC_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11396_13 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD0RA_1RG0LE_---0LF_1LD1RC_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11396_14 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD0RA_1RG0LE_---0LF_1LD1RC_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
