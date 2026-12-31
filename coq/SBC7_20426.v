(* SBC7_20426.v — 8 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20426) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20426_00 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0RA_0RB1RE_1LF0LC_1RC0LE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20426_01 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0RA_0RF1RE_1LF0LC_1RC0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20426_02 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0RA_0RF1RE_1LF0LC_1RC0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20426_03 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0RA_0RF1RE_1LF0LC_1RC0LE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20426_04 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1RG_1RB0LE_1LA1LD_1RC---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20426_05 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD0LE_0LC1RA_1LC1RE_---0RA_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20426_06 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD1LD_0LE0RA_1LF1LB_1RD0RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_20426_07 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD0RA_0RF0LE_0LF0LC_1RF1RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
