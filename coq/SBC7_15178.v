(* SBC7_15178.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15178) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15178_00 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RE0RD_0RE1LE_1LF0RA_0RG1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15178_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA0LE_1LC1LD_0RB1RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15178_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA0LE_1LC1RB_0LB1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15178_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA0LE_1LC1RE_0LB1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_15178_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA0LE_1LC1RF_1LD0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15178_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LA0LD_1RE0RB_0RF0RF_0RG1RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15178_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LA1RD_0RB0LE_0RF1RE_0LD1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15178_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE0LD_0RC1LC_1RA1RF_1RC0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15178_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE0LD_0RD1LC_1RA1RF_1RC0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15178_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE0LD_1LA0RA_1RF0LB_0RB1RA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_15178_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE0LD_1RA0LF_1RD0LB_1LC1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_15178_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE0LD_1RA0LF_1RD0LF_1LC1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15178_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE0LD_1RA1LC_1RA1RF_1RC0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15178_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LG1LD_1RB0RF_1LG1RA_0RB0LG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15178_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RC0LD_0LE---_1RD1LF_1RA1LC_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
