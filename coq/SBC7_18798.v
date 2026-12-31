(* SBC7_18798.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18798) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18798_00 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18798_01 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RG---_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18798_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_1LE0LD_1RC0LD_0RG---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18798_03 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_1RC0LE_0LF0LE_0RC1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18798_04 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_1RC0LE_0LF0LE_0RC1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18798_05 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RG---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18798_06 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_1RC1LE_0RA1RF_0RC0LA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18798_07 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RA_0LG0LE_---0LF_0RC1RD_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18798_08 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RD_0RB0LE_1LA1LD_1RC---_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18798_09 : ~halts (TM_from_str "1RB0LG_1RC0RF_1RD0LB_0RE1RD_1LF0RC_0LA---_1LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18798_10 : ~halts (TM_from_str "1RB0LG_1RC0RF_1RD0RD_0LE---_1RF1LF_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18798_11 : ~halts (TM_from_str "1RB0LG_1RC0RG_0LD0RA_0RB0RE_1LF---_0LA0LC_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18798_12 : ~halts (TM_from_str "1RB0LG_1RC0RG_0LD0RA_0RB0RE_1LF---_0LA0LG_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18798_13 : ~halts (TM_from_str "1RB0LG_1RC0RG_0LD0RA_0RB1RE_1LF---_0LC0LA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18798_14 : ~halts (TM_from_str "1RB0LG_1RC0RG_0LD0RA_0RB1RE_1LF---_0LE0LA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
