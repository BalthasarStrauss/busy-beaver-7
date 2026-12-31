(* SBC7_18092.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18092) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18092_00 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RF_0LE0RC_1RA1LC_0RG0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18092_01 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RF_0LE0RC_1RA1LC_1RD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C A [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_18092_02 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD0LB_0RE1RF_1LF1RA_0LA---_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [0;1;0;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_18092_03 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD1RD_0RE1RF_1LF1RA_0LA---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [0;1;0;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18092_04 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RE_0LA1RC_0RG0RF_1RD0RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18092_05 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RF_0LA1RE_1LA---_0RA0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18092_06 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD0RF_1LA0RE_0LC0LA_0RG0LB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_18092_07 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA---_0LA1RE_1LA1RF_0RA0RG_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_18092_08 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA---_0LA1RE_1LA1RF_0RA0RG_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_18092_09 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA---_0LA1RE_1LA1RF_0RA0RG_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18092_10 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LC1RD_1LA1RC_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18092_11 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LC1RD_1LA1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18092_12 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA1RD_1RF0LF_0RA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18092_13 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA1RD_1RF1RG_0LE0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18092_14 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA1RD_1RF1RG_0RA0RE_0LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
