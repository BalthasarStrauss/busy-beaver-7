(* SBC7_19633.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19633) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19633_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_0LA0LE_1LC1RD_0RB0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_19633_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_0LA0LE_1LC1RE_0RB0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [0] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19633_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_0LA1RE_0LA1LF_0RB0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_19633_03 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_1RC0LE_1LC1RC_---1RB_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1] [1] [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19633_04 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0LG_0LE---_1RF1LE_1RB0RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19633_05 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1LC_1LE0RF_0LA0LA_---1LA_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19633_06 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1LC_1LE0RF_0LG0LA_---1LA_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19633_07 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1LC_1LE0RF_1RB0LA_---1LA_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19633_08 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1LC_1LE0RF_1RB0LA_---1LE_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19633_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1LC_1LE1RF_0LA0LA_---0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19633_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1LC_1LE1RF_0LG0LA_---0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19633_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1LC_1LE1RF_1RB0LA_---0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19633_12 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1LC_1LE1RF_1RD0LA_---0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19633_13 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1LE_0LE---_1RF1LE_1RB0RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19633_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1RD_0LE---_1RF1LE_1RB0RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
