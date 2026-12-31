(* SBC7_18924.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18924) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18924_00 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LF1RD_1LC1LE_0RC0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18924_01 : ~halts (TM_from_str "1RB0RC_1LC1RF_0RB0LD_0LE---_1RC1LG_0RA0RA_0LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18924_02 : ~halts (TM_from_str "1RB0RC_1LC1RF_0RB0LD_0LE0LG_1RC1LD_0RA0LE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18924_03 : ~halts (TM_from_str "1RB0RC_1LC1RF_0RB0LD_0LE1LG_1RC1LD_0RA0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18924_04 : ~halts (TM_from_str "1RB0RC_1LC1RF_0RB0LD_0LE1RG_1RC1LD_0RA0LE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18924_05 : ~halts (TM_from_str "1RB0RC_1LC1RF_0RB0LD_0LE1RG_1RC1LD_0RA0LG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18924_06 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18924_07 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18924_08 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18924_09 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RB0LD_1LE1RD_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18924_10 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LF0RD_0RB0RE_0LB---_1RD0LA_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18924_11 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LF0RD_0RB0RE_0LB---_1RD0LA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18924_12 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RA1RD_1RB1LE_---0LF_0LG0LD_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18924_13 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RA1RD_1RB1LE_---0LF_0LG1LB_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18924_14 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RA1RD_1RB1LE_---0LF_0LG1RF_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.
