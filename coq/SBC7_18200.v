(* SBC7_18200.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18200) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18200_00 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1RB0LG_0RD0RF_1RE1RA_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_18200_01 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_0LB1LF_1RC1RG_1LC0LD_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_18200_02 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_0LB1LF_1RC1RG_1LF0LD_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18200_03 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1LC0LB_1RF0LB_0LG0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18200_04 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1LC0LB_1RF0LD_0LG0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18200_05 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1LC0LD_1RF0LB_0LG0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18200_06 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1LC0LD_1RF0LD_0LG0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18200_07 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1LC0LG_1RF0LG_0RG0RF_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18200_08 : ~halts (TM_from_str "1RB---_1LC0RE_1RC0LD_1LE1LC_1RF0LG_1RB1RA_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18200_09 : ~halts (TM_from_str "1RB---_1LC0RE_1RC0LD_1LE1LC_1RF0LG_1RB1RA_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18200_10 : ~halts (TM_from_str "1RB---_1LC0RE_1RC0LD_1LE1LC_1RF0LG_1RB1RA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18200_11 : ~halts (TM_from_str "1RB---_1LC0RE_1RC0LD_1LE1LC_1RF0LG_1RB1RA_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18200_12 : ~halts (TM_from_str "1RB---_1LC0RE_1RC0LD_1LE1LC_1RF1RG_1RB1RA_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18200_13 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA1LG_1RF0LB_1RB0RA_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18200_14 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA1LG_1RF0LB_1RB0RA_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
