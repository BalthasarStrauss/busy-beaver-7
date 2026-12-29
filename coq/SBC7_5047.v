(* SBC7_5047.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5047) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5047_00 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD1RF_1RA1LE_0LC0LC_0RE0RA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_5047_01 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD1RF_1RA1LE_0LC0LC_0RE0RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5047_02 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD1RF_1RA1LE_1RD0LC_0RE0RA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5047_03 : ~halts (TM_from_str "1RB0RB_1RC1LG_1RD0LF_1RE0RD_1LC0RA_1LC0LF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=0111 d1a=1 *)
Lemma sbc7_5047_04 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LC0RD_0RE0RF_1LE0LF_0RG0LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=0111 d1a=1 *)
Lemma sbc7_5047_05 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LC0RD_0RE0RF_1LE0LF_0RG0RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=0111 d1a=1 *)
Lemma sbc7_5047_06 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LC0RD_0RE0RF_1LE0LF_1RG0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=0111 d1a=1 *)
Lemma sbc7_5047_07 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LC0RD_0RE0RF_1LE0LF_1RG0RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=0111 d1a=1 *)
Lemma sbc7_5047_08 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LC0RD_0RE0RG_1LE1LF_1RB0RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=0111 d1a=1 *)
Lemma sbc7_5047_09 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LC0RD_0RE0RG_1LF1LA_1LF1LD_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_5047_10 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD0LC_---1LE_1LG0RF_0LE1LF_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_5047_11 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD0LC_---1LE_1LG0RF_0LE1LF_1RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_5047_12 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD0RF_1RB0LE_0LG1LF_0RD0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5047_13 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LD_0RE1LF_1LB---_1LG0LD_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5047_14 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LD_1LE0RF_1LG0LD_0LD---_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
