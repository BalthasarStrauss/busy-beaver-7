(* SBC7_19230.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19230) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19230_00 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_---0LA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19230_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_---0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19230_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0LA1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19230_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0LB1RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19230_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0LF0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19230_05 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0RA0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19230_06 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0RA0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19230_07 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19230_08 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0RD1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19230_09 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1LA0RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19230_10 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1LG0RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19230_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RB0RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_19230_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RD1RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19230_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RE1LF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19230_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RG0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
