(* SBC7_20370.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20370) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_20370_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE0RB_1LC0LD_1LE0RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D B [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_20370_01 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE0RB_1LC0LD_1LE0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D B [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20370_02 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE0RB_1LC0LD_1LE1LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20370_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE0RB_1LC0LD_1LE1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20370_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE0RB_1LC0LD_1LE1LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20370_05 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE0RB_1LC0LF_1LE0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_20370_06 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE0RB_1LC0LF_1LE0RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D B [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_20370_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE0RB_1LC0LF_1LE0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D B [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20370_08 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE0RB_1LC0LF_1LE1LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20370_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE0RB_1LC0LF_1LE1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20370_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE0RB_1LC0LF_1LE1LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20370_11 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE1LD_1RF0LF_1LC1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20370_12 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE1LD_1RF1LB_1LC1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20370_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE1RA_0LF0LE_1LC1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20370_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE1RA_0LF0LF_1LC0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
