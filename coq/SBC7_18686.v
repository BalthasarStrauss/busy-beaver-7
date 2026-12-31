(* SBC7_18686.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18686) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18686_00 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RB_1LB1RA_0LA0LF_1RG1LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18686_01 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RB_1LB1RA_0LA0LG_1RD1LB_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18686_02 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RB_1LB1RA_0LA0LG_1RF1LB_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18686_03 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RB_1LB1RA_0LA1LD_1RD1LG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18686_04 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RB_1LB1RA_0LA1LD_1RF1LG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18686_05 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RB_1LB1RA_0LA1LG_0LB1LB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18686_06 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RB_1LB1RA_0LA1LG_1RD1LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18686_07 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RB_1LB1RA_0LA1LG_1RF1LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18686_08 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RB_1LB1RA_0LA1RE_1RF1LG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18686_09 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RB_1LB1RA_0LA1RE_1RG1LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110001 d1=110101 d1a=- *)
Lemma sbc7_18686_10 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RB_1LB1RA_0LA1RG_1LE1LB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [1;1;0;0;0;1] [1;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18686_11 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RF_1LB1RG_1LC1RE_1RA0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18686_12 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LB1RA_0LA0LB_1RD1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18686_13 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LB1RA_0LA0LF_1RD1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18686_14 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LB1RA_0LA0LF_1RD1LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.
