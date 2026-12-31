(* SBC7_18655.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18655) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18655_00 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0LA0LA_1RC1LD_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18655_01 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0LA0RA_0RC1LD_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18655_02 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0LA0RE_0RC1LD_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18655_03 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0LA0RE_1RC1LD_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18655_04 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD1RG_1RF1LA_0RA---_0LC0RB_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18655_05 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RG_1LA0RB_1LA1LF_0RA1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18655_06 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1RC_1LA0RB_---1LF_1RF0LG_1RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18655_07 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RE_1LA1RD_0RF0LD_0LA0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18655_08 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RE_1LA1RD_1RG0RF_0LC---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18655_09 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RF_1LA1RD_---0LD_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18655_10 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RF_1LA1RD_---0LD_1RG1RB_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18655_11 : ~halts (TM_from_str "1RB0LE_1RC1RB_0LD---_1LA0RE_1RF1LG_1RD0RF_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18655_12 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RA_0RE1LA_1LD1RF_0RG---_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C B [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18655_13 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD---_1LA0RE_0RG0LF_1LA0LG_0LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18655_14 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD---_1LA0RE_0RG0LF_1LA1RD_0LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
