(* SBC7_19037.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19037) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19037_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC0LD_1RB---_0RG0LD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19037_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC0LD_1RB---_0RG0LD_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19037_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC0LD_1RB---_0RG1RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19037_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC0LD_1RB---_0RG1RG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19037_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1RE1LD_1RB0LG_1RA0LB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19037_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1RE1LD_1RB0LG_1RA1LD_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19037_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1RE1LG_1RB---_1RA0LB_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19037_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1RE1LG_1RB---_1RA0LB_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19037_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1RE1LG_1RB---_1RA0LB_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19037_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1RE1LG_1RB---_1RA1LG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19037_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LB_0RB0LG_1RA1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E E F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19037_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LB_0RB0LG_1RA1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19037_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LB_0RB0LG_1RA1RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19037_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LD_0RB1RB_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19037_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LD_0RB1RG_1RA0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
