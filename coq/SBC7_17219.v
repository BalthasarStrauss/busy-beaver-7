(* SBC7_17219.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17219) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17219_00 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RD_1RA0RE_0LF---_1LG0RG_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17219_01 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD1RG_0LE1LA_0LA0RG_0LE0LB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17219_02 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD1RG_0LE1LA_0LA0RG_0LE0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17219_03 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LD_0LE1LD_1RE1RB_0RG0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17219_04 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LD_0LE1LD_1RE1RB_0RG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17219_05 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LD_0LE1LD_1RE1RB_1RG0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17219_06 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LD_0LE1LD_1RE1RB_1RG0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17219_07 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LD_0LE1LD_1RE1RB_1RG0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17219_08 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LD_0LE1LD_1RE1RB_1RG0LB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17219_09 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LE_1RA1RE_1LC1LC_0RG1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17219_10 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LE_1RA1RE_1RE1LC_0RG1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_17219_11 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RG_1LA1LE_1RC1LC_1LA1RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [1] [1] [1;1;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_17219_12 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RG_1LA1LE_1RC1LC_1RA0LA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [1] [1] [1;1;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_17219_13 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RG_1LA1LE_1RC1LC_1RA1RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [1] [1] [1;1;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17219_14 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LA_1RA0LE_0LD1RC_---1RG_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.
