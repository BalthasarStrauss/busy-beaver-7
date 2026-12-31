(* SBC7_16861.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16861) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_16861_00 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC---_1RF0LG_1RG0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F G [0] [0] [0] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16861_01 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0LF0RG_1RG---_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16861_02 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0LF1LE_1RF1RG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16861_03 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0LF1RC_1RF1LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16861_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0LF1RC_1RF1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16861_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0LF1RC_1RF1RG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16861_06 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0LF1RC_1RG---_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16861_07 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0LF1RC_1RG---_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16861_08 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0LF1RG_1RG---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_16861_09 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0RA1LF_1RA0LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_16861_10 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0RA1LF_1RA0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_16861_11 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_1LF0LG_1RB---_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [1] [1] [1] [0;0;1] [0;1;1] [1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16861_12 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_1LF1RC_1RG---_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16861_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC1LF_0LF1LE_1RF1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_16861_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC1RG_1LF0RG_0RA1LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [1] [0] [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.
