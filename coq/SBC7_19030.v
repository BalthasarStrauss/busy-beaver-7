(* SBC7_19030.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19030) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19030_00 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RG0LD_1RE0LD_0LF0RA_---1LD_1RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19030_01 : ~halts (TM_from_str "1RB0RE_1LC0RD_---0LD_1RA0LE_0LF1RG_0RA1RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19030_02 : ~halts (TM_from_str "1RB0RE_1LC0RD_---0LD_1RA0LE_0LF1RG_0RA1RB_1LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19030_03 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LB0LD_1RA0LE_0LF0RG_0RA1RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19030_04 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LB0LD_1RA0LE_0LF0RG_0RA1RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19030_05 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LB0LD_1RA0LE_0LF0RG_0RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19030_06 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LD0LD_1RA0LE_0LF1RG_0RA0RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19030_07 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LE0LD_1RA0LE_0LF0RG_0RA1RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19030_08 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LE0LD_1RA0LE_0LF0RG_0RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19030_09 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LF1LA_1RA1RE_0RB0LE_1LA0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19030_10 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LF1LA_1RA1RE_0RB1LC_1LA0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19030_11 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LF1LA_1RA1RE_0RB1LC_1LA0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19030_12 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LF1LA_1RA1RE_0RB1LG_1LA0LF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19030_13 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LG0LD_1RA0LE_0LF0RB_0RA1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19030_14 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LG0LD_1RA0LE_0LF0RB_0RA1RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
