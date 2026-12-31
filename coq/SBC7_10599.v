(* SBC7_10599.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10599) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_10599_00 : ~halts (TM_from_str "1RB1RA_1RC1RF_0RD1LF_0LE---_1LF1LG_0RA1RG_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10599_01 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD---_1RA1LE_1LD1LF_0LE0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=101111 d1a=11 *)
Lemma sbc7_10599_02 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD1LD_1LB1LE_1RA0LC_---0RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;1;1] [1;0;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011 d1=111 d1a=- *)
Lemma sbc7_10599_03 : ~halts (TM_from_str "1RB1RA_1RC1RG_0RD0LB_1LD0LE_---0LF_1LA1LD_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [1;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011 d1=111 d1a=- *)
Lemma sbc7_10599_04 : ~halts (TM_from_str "1RB1RA_1RC1RG_0RD0LB_1LD0LE_---0LF_1LA1LD_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [1;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011 d1=111 d1a=- *)
Lemma sbc7_10599_05 : ~halts (TM_from_str "1RB1RA_1RC1RG_0RD0RA_1LD0LE_---0LF_1LA1LD_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [1;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011 d1=111 d1a=- *)
Lemma sbc7_10599_06 : ~halts (TM_from_str "1RB1RA_1RC1RG_0RD0RA_1LD0LE_---0LF_1LA1LD_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [1;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_10599_07 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LC0LD_0LA1LE_1LF0LD_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_10599_08 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LC0LD_1RB1LE_1LF0LD_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_10599_09 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0LE_1LF0LE_0LA1LD_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_10599_10 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0LE_1LF0LE_1RB1LD_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100111 d1=111111 d1a=11111 *)
Lemma sbc7_10599_11 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RD_0RF1LE_1LF0LB_1RA0LC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100111 d1=111111 d1a=11111 *)
Lemma sbc7_10599_12 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RD_0RF1LE_1LF0LB_1RA0LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_10599_13 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RD_1LE0LC_1LF1RC_1RA0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_10599_14 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RD_1LE0LC_1LF1RF_1RA0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.
