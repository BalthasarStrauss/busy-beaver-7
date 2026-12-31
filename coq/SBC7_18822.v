(* SBC7_18822.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18822) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18822_00 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LG0LD_1RA1LE_0RF1LF_0RF0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18822_01 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LG0LD_1RA1LE_0RF1RG_---0LB_1RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18822_02 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LG0LD_1RA1LE_0RF1RG_---0LB_1RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18822_03 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA0LE_0RF1LE_0LB0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18822_04 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA0LE_0RF1LE_0LB1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18822_05 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF0LE_1RG0LB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18822_06 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF0LE_1RG0LB_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18822_07 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF0LG_---0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18822_08 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF0LG_---0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18822_09 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF0LG_0LB0LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18822_10 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF0LG_1LB0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18822_11 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF0LG_1LC0LF_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18822_12 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF0LG_1LE0LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18822_13 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF0LG_1LG0LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18822_14 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF1LF_0RD0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
