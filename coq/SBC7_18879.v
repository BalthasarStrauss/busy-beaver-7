(* SBC7_18879.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18879) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18879_00 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD0RE_1RA0LE_1RB1LF_0RF0LC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18879_01 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD0RE_1RB0LE_1RB1LF_0RF0LC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18879_02 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LD_0RE1LF_1LB---_1LG0LD_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18879_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LD_0RE1LF_1LB---_1RG0LD_1RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18879_04 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LD_1RE1LF_0LD---_1LG0LD_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18879_05 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_1LC---_0LB1LF_1LG0LE_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18879_06 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_1LC---_0RE1LF_1LG0LE_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18879_07 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_1LC---_0RF1LF_1LG0LE_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18879_08 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1RF_0RG1LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18879_09 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1RF_1RG1LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18879_10 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LG_1LB---_0RB1LC_1RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18879_11 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LG_1LB---_0RF1LC_1RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18879_12 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1LE---_1LG0LF_0LB1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18879_13 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1LE---_1LG0LF_0RE1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18879_14 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1LE---_1LG0LF_0RF1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
