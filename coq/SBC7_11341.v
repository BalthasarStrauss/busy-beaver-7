(* SBC7_11341.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11341) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11341_00 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0LF1LE_1RG---_1RG1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_11341_01 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0RA1LF_1RA1LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11341_02 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0RE1LF_1RA0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11341_03 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0RE1LF_1RA0LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11341_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0RE1LF_1RA1LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11341_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0RE1LF_1RA1LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_11341_06 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0RF0LF_0RC1LG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11341_07 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_1LF1LE_1RG---_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=110 d1a=- *)
Lemma sbc7_11341_08 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_1LF1LG_0RB---_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_11341_09 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_1RA0LF_0RC0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_11341_10 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_1RA0LF_0RC0LG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_11341_11 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_1RA0LF_0RC1LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_11341_12 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_1RA0LF_0RC1LG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11341_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_1RA1LF_0LG1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11341_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_1RA1LF_0LG1LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
