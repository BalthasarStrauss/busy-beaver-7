(* SBC7_6782.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6782) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6782_00 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_0LF---_1RC1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6782_01 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF---_1RA0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6782_02 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF---_1RA0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6782_03 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF---_1RC0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6782_04 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF---_1RC0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6782_05 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF---_1RF0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6782_06 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF---_1RF0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6782_07 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF---_1RG0LB_0LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6782_08 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF0LA_1RA0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6782_09 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF0LA_1RA0RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6782_10 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF0LA_1RC0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6782_11 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF0LA_1RC0RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6782_12 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF0LB_1RE0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6782_13 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF0RD_1RE0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6782_14 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF0RG_1RE0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.
