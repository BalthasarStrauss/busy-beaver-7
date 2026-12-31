(* SBC7_14707.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14707) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14707_00 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD0LF_1RE0LA_1RC0LE_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14707_01 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD0LF_1RE0LA_1RC0LE_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_14707_02 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD0LE_1RE0RG_0LF---_0LD1LG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [0] [0] [1;0] [0] [0;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14707_03 : ~halts (TM_from_str "1RB0RC_1RC1LG_0RD0LC_1RE1RF_1LD---_0RA0LB_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=111 d1=110 d1a=- *)
Lemma sbc7_14707_04 : ~halts (TM_from_str "1RB0RC_1RC1RA_0RD0LF_1LE0RB_0LF1LG_1RA0LD_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [0] [1] [1;1;1] [1;1;0] [1;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14707_05 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD0LC_1LE1RG_0LF0LA_1RC1LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14707_06 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD0LC_1LE1RG_0LF1LA_1RC1LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14707_07 : ~halts (TM_from_str "1RB0RC_1RC1RC_0RD1RG_0LE0LD_1LF---_0LA1LF_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14707_08 : ~halts (TM_from_str "1RB0RC_1RC1RD_0LB1RD_1RE0RA_0RF0LG_1LG---_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_14707_09 : ~halts (TM_from_str "1RB0RC_1RC1RD_0LD0LG_1RF1LE_1RA0LC_0RA---_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14707_10 : ~halts (TM_from_str "1RB0RC_1RC1RD_0LD0RE_1RE0LD_1LF1RG_1LD1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14707_11 : ~halts (TM_from_str "1RB0RC_1RC1RD_0RD0LD_0LE1RG_1RF0LC_1LF0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14707_12 : ~halts (TM_from_str "1RB0RC_1RC1RD_0RD0LD_1LE1RF_0LB0RF_0RA0LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14707_13 : ~halts (TM_from_str "1RB0RC_1RC1RD_0RD0LD_1LE1RG_0LB0RF_0LC0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14707_14 : ~halts (TM_from_str "1RB0RC_1RC1RD_0RD0LE_1LE0LG_0LB0RF_1LG0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
