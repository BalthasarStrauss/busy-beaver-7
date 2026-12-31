(* SBC7_10589.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10589) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10589_00 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LG_1LA0LE_---0LC_1LF1RD_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10589_01 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RD_0RB0LE_0LG1LF_0LA0LE_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10589_02 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RD_0RB0LE_0LG1LF_0LA0LE_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10589_03 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RG_0LE0LD_1RF1LD_0RC---_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10589_04 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD0LE_0LC1LF_0LB1LC_0RA1LG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10589_05 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD0LE_0LC1LF_1LB1LC_0RA1LG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_10589_06 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD0RG_1LE0LF_1LA0LF_0LA1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_10589_07 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD0RG_1LE0LF_1RA0LF_0LA1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_10589_08 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD0RG_1LE0LF_1RA1RF_0LA1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10589_09 : ~halts (TM_from_str "1RB1RA_1RC0RG_0LD---_1RF0LE_1LD1LE_0LC0RA_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10589_10 : ~halts (TM_from_str "1RB1RA_1RC0RG_0LD0LD_1LE1RD_1RF0LD_---0RA_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10589_11 : ~halts (TM_from_str "1RB1RA_1RC0RG_0LD1RC_1RF0LE_1LD1LE_---0RA_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10589_12 : ~halts (TM_from_str "1RB1RA_1RC0RG_0LD1RF_1LE0RC_0LA1LE_---0RD_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10589_13 : ~halts (TM_from_str "1RB1RA_1RC0RG_0LD1RF_1LE0RD_1LF---_1RA0LB_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011 d1=111 d1a=- *)
Lemma sbc7_10589_14 : ~halts (TM_from_str "1RB1RA_1RC0RG_0RD0RA_1LD0LE_---0LF_1LA1LD_1LB0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [1;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.
