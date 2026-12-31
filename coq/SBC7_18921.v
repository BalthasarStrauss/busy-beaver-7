(* SBC7_18921.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18921) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18921_00 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE0LD_1LC1RB_0RA0RF_1RG---_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18921_01 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE0LD_1LC1RB_0RA0RF_1RG---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18921_02 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE0LD_1LC1RD_0RA0RF_1RG---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18921_03 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE0LD_1LC1RF_0RA0RF_1LG---_0RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18921_04 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE0LD_1LC1RF_0RA1LD_0RC0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18921_05 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE0LD_1LC1RG_0RA0RF_1RA---_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18921_06 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE0LD_1LC1RG_0RA0RF_1RA---_1LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18921_07 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE1LD_0RD0LB_0RA0RF_1RG---_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18921_08 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE1LD_0RD0LB_0RA0RF_1RG---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18921_09 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE1LD_0RD0LB_0RA0RF_1RG---_0RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18921_10 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE0LC_1RF0LG_0RA---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [0] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18921_11 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE0LF_1RC0LF_1RF1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E C [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18921_12 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE0LF_1RC0LF_1RG1LC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18921_13 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE0LG_1RC0LF_1RB1LC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18921_14 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE0LG_1RC0LF_1RF1LC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.
