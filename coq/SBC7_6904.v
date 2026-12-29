(* SBC7_6904.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6904) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6904_00 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_0RG0LF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6904_01 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6904_02 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6904_03 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6904_04 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6904_05 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6904_06 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6904_07 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6904_08 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6904_09 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6904_10 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6904_11 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6904_12 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6904_13 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6904_14 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
