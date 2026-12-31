(* SBC7_19223.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19223) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19223_00 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LB0LD_1RA0LE_0LF0RB_0RA1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19223_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LB0LD_1RA0LE_0LF0RB_0RA1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19223_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LB0LD_1RA0LE_0LF0RB_0RG1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19223_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LD0LC_1RE1LF_0LD---_1RA1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19223_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1RA0LE_0LF0RB_0RA1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19223_05 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1RA0LE_0LF0RB_0RA1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19223_06 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1RA0LE_0LF0RB_0RG1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=111 *)
Lemma sbc7_19223_07 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1RA0LE_0LF0RB_1RF1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19223_08 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1RA1LE_0RF0LB_1RA0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19223_09 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1RA1LE_0RF1LE_1RA0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19223_10 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE1LA_1RA0LE_1LF---_0RC0LF_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19223_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_1RA0LE_1RC---_1LA1LC_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19223_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_1RA0LE_1RC---_1LA1LC_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19223_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_1RA0LE_1RC---_1LA1LC_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19223_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_1RA1LE_0RE0LB_0RD0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;0] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
