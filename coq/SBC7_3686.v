(* SBC7_3686.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3686) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_3686_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RG_0LA0LE_1LG1LA_0LA---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_3686_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RG_0LD0LE_1LG1LA_0LA---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3686_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RG_0LE0LD_1LA1LD_0RC---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3686_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RG_1LA1RD_0LD0RD_0RB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3686_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD---_1LA0RG_1LA1LE_1RD1RE_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3686_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LE_0LA---_1RF1LA_1LG1RB_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3686_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LE_0LA---_1RF1LC_1LG1RB_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111110 d1a=1111 *)
Lemma sbc7_3686_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LE_0LA---_1RF1LF_1RG0LC_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_3686_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LE_0LA0LE_1RF1LF_0RA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_3686_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LE_0LA1RB_0LD1LE_1RB0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_3686_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LE_0LA1RD_1RF1LF_0RA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3686_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LE_0LC---_1RF1LA_1LG1RB_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111110 d1a=1111 *)
Lemma sbc7_3686_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LE_0LC---_1RF1LF_1RG0LC_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_3686_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LE_0LC0LE_1RF1LF_0RA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_3686_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LE_0LC0RD_1RF1LF_0RA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
