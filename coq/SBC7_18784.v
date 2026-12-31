(* SBC7_18784.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18784) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18784_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE0RB_1RC1RF_1LA0LB_1LE0RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18784_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RA0LD_1RA1LE_0RF0LB_0RA0LB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18784_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RA0LD_1RA1LE_0RF1LE_0RA0LB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18784_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RA0LD_1RE1LF_1RB0RA_0RF0LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18784_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RA0LD_1RE1LF_1RB0RA_0RF0LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18784_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RE0LD_0RE0RF_0LB0RA_0LG---_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18784_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RE0LD_0RE1RF_0LB0RA_1LE---_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18784_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RE0LD_1RE1LF_1RB0RA_1RA0LB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18784_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RE0LD_1RE1LF_1RB0RA_1RA1LF_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18784_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RE0LD_1RE1LF_1RB0RE_0RA0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18784_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_---0RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18784_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0LF0RA_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18784_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0RA0LG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18784_13 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0RA0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18784_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1LB0RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
