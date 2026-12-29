(* SBC7_6096.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6096) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6096_00 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD0LD_0LG0LE_0RA1RF_1LB---_1RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6096_01 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD0LD_0LG0LE_0RA1RF_1LC---_1RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_6096_02 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD0LE_0LF1LE_0RA0LC_1RG---_1LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_6096_03 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD0LE_0LF1LE_0RA0LC_1RG---_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_6096_04 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD0LE_1LF1LE_0RA0LC_1RG---_1LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_6096_05 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD0LE_1LF1LE_0RA0LC_1RG---_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_6096_06 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD0LE_1LF1LE_0RA0LC_1RG---_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_6096_07 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD0RB_1RE0LE_0RF1LC_1LC1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6096_08 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD1LD_1RE1LC_0RB0LF_---1LB_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_6096_09 : ~halts (TM_from_str "1RB0RE_1RC1RG_0RD0RB_1LE0RA_0LF---_1RB1LF_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;1;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6096_10 : ~halts (TM_from_str "1RB0RE_1RC1RG_0RD0RD_1RE0LF_1RF0RA_1LD1LC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6096_11 : ~halts (TM_from_str "1RB0RE_1RC1RG_0RD0RF_1RE1LF_0LF0RB_1LD0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6096_12 : ~halts (TM_from_str "1RB0RE_1RC1RG_0RD0RF_1RE1LF_1RF0RB_1LD0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6096_13 : ~halts (TM_from_str "1RB0RE_1RC1RG_0RD1RA_1RE---_1LF0RA_1LB1LG_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6096_14 : ~halts (TM_from_str "1RB0RE_1RC1RG_0RD1RA_1RE---_1LF0RA_1LB1LG_1LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
