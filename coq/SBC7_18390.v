(* SBC7_18390.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18390) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18390_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LB_1LE0RB_1RB---_1RA0RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18390_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LB_1LE0RD_1RB---_1RA0RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18390_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LB_1LE0RD_1RB---_1RA0RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=11 *)
Lemma sbc7_18390_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LD_0LE0LB_1LF---_1RG1RF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18390_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LG_0LE0RD_0RB---_1RA0RG_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18390_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RB_1RE0LB_1RA---_1RG0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18390_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RB_1RE0LB_1RA1RB_1RG0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18390_07 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RB_1RE0LB_1RD0RB_1RG1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18390_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RB_1RE0LB_1RE0RB_1RG1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18390_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RB_1RE1LA_1RA0RA_1LD0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18390_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1RF_1LE1LD_1RC1LF_0RA1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18390_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD0LB_0LE0RG_1LA1RA_1RD0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18390_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD0LB_0LE0RG_1LA1RA_1RD0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18390_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD0LE_0LE0RG_1LA1RA_1RD0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18390_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD0LE_0LE0RG_1LA1RA_1RD0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
