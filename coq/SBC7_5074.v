(* SBC7_5074.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5074) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5074_00 : ~halts (TM_from_str "1RB0RB_1RC1RG_0LD0RF_1LE1RD_1RA0LD_0RA1LE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_5074_01 : ~halts (TM_from_str "1RB0RB_1RC1RG_0LD1LA_0LG1LE_1LD0RF_---0LE_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5074_02 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_0LE0LE_0LF1LE_1RA1RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5074_03 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_1LE0LD_0LF1LE_1RA1RC_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5074_04 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_1LE0LD_0LF1LE_1RA1RC_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5074_05 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_1LE0LD_0LF1LE_1RA1RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5074_06 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_1RE1LA_0LF0LF_0LB1LF_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5074_07 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD0LE_0LE---_0LF1LE_1RA1LE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5074_08 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD0LE_0LE---_0LF1LE_1RA1RD_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5074_09 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD0LF_0LE---_0LF1LE_1RA1LE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5074_10 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD0LF_0LE---_0LF1LE_1RA1RD_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0001 d1=1011 d1a=101 *)
Lemma sbc7_5074_11 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD0RA_1LE0LD_0LF1LE_1LB1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;0;1;1] [1;1;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5074_12 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD0RA_1RE0LE_1LF---_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5074_13 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD0RA_1RE0LF_1RF0RB_1LD1LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5074_14 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD---_0LE1LD_1RF1RG_1RB0LC_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
