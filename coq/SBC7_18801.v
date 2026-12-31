(* SBC7_18801.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18801) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18801_00 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD0RC_1LE0RB_1RC0LB_0RA0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18801_01 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1RG0LE_---1LF_0RA1LA_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_18801_02 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RD_0RB0RE_0LF1LE_0LC1LA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_18801_03 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RD_0RB0RE_0LF1LE_0LC1LA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18801_04 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1RF_---0LE_1LC1LA_0RB0LG_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18801_05 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1RF_---0LE_1LC1LA_0RB0LG_1RG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_18801_06 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD---_1LE1RA_0LG0LF_1LD0LE_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LB_1LD---_1RE1LA_0RG0RF_1RD0RE_0LC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18801_07 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD0LB_0RE1RD_1LF0RC_0LA---_1LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18801_08 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LD---_1RF0RE_1LF1RF_0RA0RD_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18801_09 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LD0LE_1RF1LE_0RA0LC_0RG---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18801_10 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD0RB_1RE0LE_0RF0RB_0LG---_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18801_11 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD---_1RF0LE_0RE1RF_0RA0RD_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18801_12 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD0RD_0RG0LE_---1LF_0LC0RA_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18801_13 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_0RA0RE_1RD0RF_0LC1RD_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18801_14 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_0RA0RE_1RD1RF_0LA0LD_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
