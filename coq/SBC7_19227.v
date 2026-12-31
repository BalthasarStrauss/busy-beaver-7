(* SBC7_19227.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19227) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19227_00 : ~halts (TM_from_str "1RB0RG_1LC0RD_0RG0LD_1RA1LE_0RE0LF_1LC---_1RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19227_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_0RG0LD_1RA1LE_0RE0LF_1LC---_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19227_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD0LD_1RA0LE_0LF1RC_0RA1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19227_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD0LD_1RA0LE_0LF1RC_0RA1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19227_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD0LD_1RA0LE_0LF1RC_0RC1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19227_05 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD0LD_1RA0LE_0LF1RC_0RG1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=111 *)
Lemma sbc7_19227_06 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD0LD_1RA0LE_0LF1RC_1RF1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19227_07 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LF0LD_1RA1LE_0RE0LB_0RA---_0LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19227_08 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LF0LD_1RA1LE_0RE0LB_0RA---_1RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19227_09 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LF0LD_1RA1LE_0RE0LB_0RF1RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19227_10 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LF0LD_1RA1LE_0RE0LB_1RE---_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19227_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LF0LD_1RA1LE_0RE0LB_1RE0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19227_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LF0LD_1RA1LE_0RE0LB_1RF1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19227_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LF0LD_1RA1LE_0RE0LB_1RG---_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19227_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LF0LD_1RA1LE_0RE0LB_1RG---_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
