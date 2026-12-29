(* SBC7_4576.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4576) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4576_00 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD---_0LB1LE_1LF0LC_1RB1LF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4576_01 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD---_0LB1LE_1RF0LC_1RB1LF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4576_02 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD---_0RD1LE_1LF0LC_1RB1LF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4576_03 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD---_0RD1LE_1RF0LC_1RB1LF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_4576_04 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD---_0RF1LE_1RF0LD_1RA1RA_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4576_05 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD---_1RE1LD_1RA1LF_0LD0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_4576_06 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD1RG_0LG1LE_---0LF_1LC0RA_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_4576_07 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD1RG_0LG1LE_---0LF_1LC0RB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_4576_08 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD1RG_1LB0LE_1RA0RF_1LC---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_4576_09 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD1RG_1LG1LE_---0LF_1LC0RA_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_4576_10 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD1RG_1LG1LE_---0LF_1LC0RB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_4576_11 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD1RG_1LG1LE_---0LF_1LC0RD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_4576_12 : ~halts (TM_from_str "1RB0LG_1RC1RG_0RD0RG_1LE0RB_0LF---_1LG0LD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4576_13 : ~halts (TM_from_str "1RB0LG_1RC1RG_0RD1RA_1LE0RB_1LF---_0LA1RC_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_4576_14 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD0RA_0LC0LE_1RA0LF_0LB0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.
