(* SBC7_14586.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14586) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14586_00 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0LE---_1LG0LF_1LE1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14586_01 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0LE---_1LG0LF_1RE1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14586_02 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0LE---_1LG0LF_1RF1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14586_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0LE---_1RG0LF_0LE1LE_1RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14586_04 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1LC0RE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14586_05 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1LC0RE_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14586_06 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD1RD_0LE---_1LG0LF_0RB1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14586_07 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD1RD_0LE---_1LG0LF_0RE1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14586_08 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD1RD_0LE---_1LG0LF_0RF1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14586_09 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD1RD_0LE---_1LG0LF_1LE1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14586_10 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD1RD_0LE---_1LG0LF_1RF1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14586_11 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_0LE1RF_1LF1RE_1RG0LE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14586_12 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LD_0LF---_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14586_13 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LE_0LF1RG_1RA1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14586_14 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LF_0LD0RG_1LD1RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
