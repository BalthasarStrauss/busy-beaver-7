(* SBC7_18881.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18881) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18881_00 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1LC1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18881_01 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1LC1LC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18881_02 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1RA1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18881_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1RA1LC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18881_04 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1RC1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18881_05 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1RC1LC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18881_06 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1RE1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18881_07 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1RE1LC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18881_08 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1RF1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18881_09 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1RF1LC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18881_10 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_1RF1RG_1LC1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18881_11 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_1RF1RG_1LC1LC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18881_12 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE1LD_1RF1RA_0LC---_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18881_13 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD1RG_1LE1LE_1LF0LD_1RB0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18881_14 : ~halts (TM_from_str "1RB0RB_1RC1RD_1RD---_1RE0RA_0LE0LF_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
