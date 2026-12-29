(* SBC7_6701.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6701) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6701_00 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1RA1LE_0RF0LB_1RA1RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6701_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1RA1RC_0RD1LF_0RF0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6701_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0RD_1RF0LB_1LA0LA_0RB0RF_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6701_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0RD_1RF0LB_1LA0LA_0RB0RF_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=001010 d1a=001 *)
Lemma sbc7_6701_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE1LD_1RE---_1RG0LF_1LC0LF_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;0;1;0;1;0] [0;0;1;0;0;1] [0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100000 d1=100010 d1a=10001 *)
Lemma sbc7_6701_05 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE1LD_1RE---_1RG0LF_1LC1RC_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;0;1;0] [1;0;0;1;0;0] [1;0;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6701_06 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE1RB_1LD0LC_1RF1LC_0RA0RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6701_07 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE1RB_1LE1RA_1LF0RB_0LA0RE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6701_08 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_1RA0LE_1LC---_1LA1LC_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6701_09 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_1RA0LE_1LC---_1LA1LC_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_6701_10 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_1RA0LE_1LC---_1LG1LD_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_6701_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_1RA1LE_0RE0LC_0RG1RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6701_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF1LA_1RA1RE_0RB---_1LA0LF_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6701_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF1LD_1RE1RA_0RB0RE_1LA0LB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6701_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF1RD_1LF0RE_1RC0RG_0LA0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
