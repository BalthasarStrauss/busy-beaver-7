(* SBC7_17010.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17010) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17010_00 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_0LE1RA_---0LF_1LC0RA_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17010_01 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_0RE1RA_0LF0LB_0LC---_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17010_02 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_0RE1RA_0LF0LB_1LC---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17010_03 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD1LG_1LE1RA_---0LF_1LC0RA_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17010_04 : ~halts (TM_from_str "1RB1RE_0RC0RB_0LD0RA_0RE1RG_0LF---_1RC0LG_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17010_05 : ~halts (TM_from_str "1RB1RE_0RC0RB_0LD1RA_0LA0LF_1RF---_1LD0LG_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17010_06 : ~halts (TM_from_str "1RB1RE_0RC0RB_0LD1RA_0LA0LG_0RF---_1LD1LC_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17010_07 : ~halts (TM_from_str "1RB1RE_0RC0RB_0LD1RA_0LA0LG_1RF0LB_1LD---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011000 d1=111000 d1a=1 *)
Lemma sbc7_17010_08 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0RF_0LA1LD_0LD---_0RG0LC_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0;1;0] [0] [0;1;1;0;0;0] [1;1;1;0;0;0] [1;0;1;0;1;0] [1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17010_09 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD1RA_0LA0LF_0LD---_0RC0LG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17010_10 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD1RA_0LA0LG_1LF---_0RF1RD_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17010_11 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD1RA_0LA1LF_1LF0RG_0RE0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17010_12 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD1RA_0LA1LG_1LE0RF_---0LC_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17010_13 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD1RA_0LA1RG_1LE0RF_---0LC_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17010_14 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD1RF_0LA0RF_1LD---_1RG0LE_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
