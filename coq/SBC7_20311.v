(* SBC7_20311.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20311) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20311_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_1LB0RA_1RD0LG_1LC0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20311_01 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RA0LD_0RE0LG_0LF1RA_1RA---_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20311_02 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RA0LD_0RE0LG_0LF1RA_1RA---_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20311_03 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_0LF0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20311_04 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_0LG---_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20311_05 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_0LG---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20311_06 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_0LG---_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20311_07 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_1LF0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20311_08 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD0LC_0RE1RG_0LB1RF_0RG---_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_20311_09 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD1LD_0LB1RE_0RA0LE_1RE1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_20311_10 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0LF0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [1] [0;1] [1] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20311_11 : ~halts (TM_from_str "1RB1RF_1LC0RE_---0LD_1LA0LG_1RA0RF_0LE1RE_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20311_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_---0LD_1LA0LG_1RA0RF_0LE1RE_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20311_13 : ~halts (TM_from_str "1RB1RF_1LC0RE_---1LD_1LA0LB_0RA1LE_1LG0RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20311_14 : ~halts (TM_from_str "1RB1RF_1LC0RE_---1LD_1LA0LB_0RA1RF_1LD0RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
