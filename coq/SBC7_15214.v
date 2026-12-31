(* SBC7_15214.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15214) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15214_00 : ~halts (TM_from_str "1RB0RG_1RC0LB_1RD---_0LE0LA_1RF1LE_0RA0LD_0LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15214_01 : ~halts (TM_from_str "1RB0RG_1RC0LB_1RD---_0LE0RA_0RF1LE_0LA0LF_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15214_02 : ~halts (TM_from_str "1RB0RG_1RC0LB_1RD---_0LE0RA_1LE0LF_0LA1RE_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15214_03 : ~halts (TM_from_str "1RB0RG_1RC0LB_1RD0LF_0LE0RA_---1LC_0LA1RG_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15214_04 : ~halts (TM_from_str "1RB0RG_1RC0LB_1RD0LF_0LE0RA_0RC1LE_0LA---_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15214_05 : ~halts (TM_from_str "1RB0RG_1RC0LB_1RD0LF_0LE0RA_0RC1LE_0LA---_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15214_06 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RA_1LE1RD_1RG0LF_---0LD_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15214_07 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RA_1LE1RD_1RG1LF_---0RB_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15214_08 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RA_1LE1RD_1RG1LF_---0RB_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15214_09 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RA_1LF0RE_1LE0RB_1RF1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15214_10 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LD_1LE1RF_0LB0RC_0RA0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15214_11 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LD_1LE1RF_0LB0RC_1LD0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15214_12 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RD_0LB1RF_---0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15214_13 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RD_0LB1RF_0RA0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15214_14 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RD_0LB1RF_0RC0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
