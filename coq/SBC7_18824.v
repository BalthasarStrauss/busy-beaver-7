(* SBC7_18824.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18824) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18824_00 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0LB1RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18824_01 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0RD1LG_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18824_02 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA1LE_0RE0LB_0RG1RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18824_03 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RA1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_18824_04 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RD1RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18824_05 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RE1LG_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_18824_06 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RG1RC_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18824_07 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RG1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_18824_08 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1RG1RF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18824_09 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA1LE_0RE0LF_1LC0LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18824_10 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA1LE_0RE0LF_1LC0LG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18824_11 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA1LE_0RE0LF_1LC0LG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18824_12 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA1LE_0RE0LF_1LC1LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18824_13 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RG0LD_1RA1LE_0RE0LF_1LC---_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18824_14 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RG0LD_1RA1LE_0RE0LF_1LC---_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
