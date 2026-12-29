(* SBC7_6474.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6474) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_6474_00 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LB0LE_0LA1LA_1RG0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_6474_01 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LB0LE_0LA1LA_1RG0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6474_02 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LB0LE_0LD1LA_1RG0LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6474_03 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LB0LE_0LD1LA_1RG0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_6474_04 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LB0LE_0LG1LA_1RA0LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6474_05 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LB0LE_0LG1LA_1RA0LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6474_06 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LB0LE_0LG1LA_1RA0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_6474_07 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LB0LE_0LG1LA_1RA0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_6474_08 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LB0LE_0LG1LA_1RG0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=1111 *)
Lemma sbc7_6474_09 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LB0LE_1LG1LA_1RA0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_6474_10 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LB0LE_1LG1LA_1RA0LC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6474_11 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LB0LE_1LG1LA_1RA0LC_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_6474_12 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LG0LE_---1LA_1RA0LC_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_6474_13 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LG0LE_---1LA_1RA0LC_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6474_14 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LG0LE_---1LA_1RA0LC_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
