(* SBC7_18813.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18813) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18813_00 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RF0LD_1LE0LD_1RA0LD_0LE0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18813_01 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RF0LD_1LE0LD_1RA0LD_0LE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18813_02 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RF0LD_1LE0LG_1RA0LD_0LE0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18813_03 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RF0LD_1LE0LG_1RA0LD_0LE0RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18813_04 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RF0LD_1LE1LG_1RA0LD_1RB1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18813_05 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RF0LD_1LE1LG_1RA0LD_1RB1LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18813_06 : ~halts (TM_from_str "1RB0RA_1LC0RD_---0LD_1RA0LE_0LF1RG_0RA1RB_1LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18813_07 : ~halts (TM_from_str "1RB0RA_1LC0RD_---0LD_1RA1LE_0RE0LF_1LG---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1011 *)
Lemma sbc7_18813_08 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LE0LD_1RA0LE_0LF0RB_0RG1RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18813_09 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LE0LD_1RA1LE_0RF0LG_1RA0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18813_10 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LE0LD_1RA1LE_0RF1LG_0LG0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18813_11 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LE0LD_1RA1LE_0RF1LG_1RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18813_12 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LE0LD_1RA1LE_0RF1LG_1RA0LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18813_13 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LE0LD_1RA1LE_0RF1RG_0RG0LB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18813_14 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LE0LD_1RA1LE_0RF1RG_1RA0LB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
