(* SBC7_16859.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16859) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16859_00 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_0LF0RB_1RF1LG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16859_01 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_0LF0RB_1RF1LG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16859_02 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_0LF0RB_1RG---_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16859_03 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_0LF0RB_1RG---_1RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16859_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_0LF0RB_1RG---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16859_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_0LF0RB_1RG---_1RG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16859_06 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_0LF0RD_1RF1LG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16859_07 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_0LF0RD_1RG---_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16859_08 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_0LF0RD_1RG---_1RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16859_09 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_0LF0RD_1RG---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16859_10 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_0LF0RD_1RG---_1RG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16859_11 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_1LF0RB_1RF1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16859_12 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_1LF0RB_1RF1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16859_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_1LF0RB_1RG---_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16859_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE0LD_1LC0RB_1LF0RB_1RG---_1RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
