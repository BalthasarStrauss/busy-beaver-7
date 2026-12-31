(* SBC7_15196.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15196) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15196_00 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LB_0LA1RE_1RF0RG_---0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15196_01 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LB_0LA1RE_1RF0RG_---1LD_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15196_02 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LB_0RA1RE_1RF1LD_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15196_03 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE0LF_1RF1LC_1RA1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15196_04 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE1LC_1RF1LC_1RE1RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15196_05 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE1LC_1RF1LC_1RF1RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15196_06 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE1LF_1RF1LC_1RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15196_07 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE1LF_1RF1LC_1RA1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15196_08 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE1LF_1RF1LC_1RA1RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15196_09 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE1LF_1RF1LF_1RA0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15196_10 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE1LF_1RF1LF_1RA0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15196_11 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE1LF_1RF1LF_1RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15196_12 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE1LG_1RF1LC_1RA---_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15196_13 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE1RD_0RF1LF_1RA0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15196_14 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE1RD_1RF1LC_1RE1RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
