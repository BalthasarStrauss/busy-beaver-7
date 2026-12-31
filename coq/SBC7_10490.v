(* SBC7_10490.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10490) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_10490_00 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD0RG_1RE1LG_1RF---_0LF0LD_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_10490_01 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD0RG_1RE1LG_1RF---_0LG0LD_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_10490_02 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD0RG_1RE1LG_1RF---_0LG1LC_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_10490_03 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD0RG_1RE1LG_1RF---_0LG1RF_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10490_04 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD1RA_1RE1LG_1LF---_0LG1RF_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10490_05 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD1RA_1RE1LG_1RF---_0LF0LD_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10490_06 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD1RA_1RE1LG_1RF---_0LG0LD_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10490_07 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD1RA_1RE1LG_1RF---_0LG1RF_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_10490_08 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD1RF_1LE0LG_0RA0LD_0RA---_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111010 d1=101010 d1a=- *)
Lemma sbc7_10490_09 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD1RF_1LE0LG_0RC0LD_0RA---_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10490_10 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LA---_1RE0LF_1LD0RA_1LA1LG_1LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10490_11 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LA---_1RE0LG_1LF0RA_1LD0LG_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_10490_12 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LA---_1RE0RF_1LF0RA_0LD0LG_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10490_13 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LA0LG_0RE0RF_1LF1RA_0LG---_0LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10490_14 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LA0LG_0RE0RF_1LF1RA_1RG---_0LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
