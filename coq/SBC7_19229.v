(* SBC7_19229.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19229) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19229_00 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RF1LF_0RD0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19229_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RF1LF_0RF0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19229_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RF1RG_---0LB_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19229_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RE1LF_1RB0RA_0RF0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19229_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RE1LF_1RB0RA_0RF0LB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19229_05 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RE1LF_1RB0RA_0RF0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19229_06 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RB0LD_1RA1RE_0LF---_1LA0LF_0RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19229_07 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RB1RD_1RA1LE_0RE0LF_1LC0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19229_08 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RB1RD_1RA1LE_0RF0LF_1LC0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19229_09 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RD1LC_1RF0LE_0RB1LA_1RA0RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19229_10 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RE0LD_1RA1LE_0RE0LF_1LC0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19229_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RE0LD_1RA1LE_0RE0LF_1LC0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19229_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RE0LD_1RA1LE_0RE0LF_1LC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19229_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA0LE_0RF1RB_0LB1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19229_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA0LE_0RF1RE_0LB1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.
