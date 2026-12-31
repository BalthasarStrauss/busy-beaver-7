(* SBC7_18825.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18825) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18825_00 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RG0LD_1RA1LE_0RE0LF_1LC---_0LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18825_01 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RG0LD_1RA1LE_0RE0LF_1LC---_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18825_02 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RG0LD_1RA1LE_0RE0LF_1LC---_1LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18825_03 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RG0LD_1RA1LE_0RE0LF_1LC---_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18825_04 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RG0LD_1RA1LE_0RE0LF_1LC1LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18825_05 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RG0LD_1RA1LE_0RF1LE_---0LB_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18825_06 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LF0LD_1RA1LF_1RA0LB_0RE0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18825_07 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LF0LD_1RA1LF_1RA0LB_0RE1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18825_08 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LF0LD_1RA1LF_1RA0LB_0RE1RG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18825_09 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LF0LD_1RA1LF_1RA0LB_0RE1RG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18825_10 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LF0LD_1RA1LF_1RA0LG_0RE0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18825_11 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LG0LD_1RA0LF_1LB1RD_0RE0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A D [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18825_12 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LG0LD_1RA1LF_1RA0LB_0RE0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18825_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LG0LD_1RA1LF_1RA0LB_0RE0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18825_14 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LG0LD_1RA1LF_1RA0LB_0RE1LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
