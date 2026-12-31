(* SBC7_18463.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18463) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18463_00 : ~halts (TM_from_str "1RB0LD_0RC1RG_0LD0RE_1RE0LE_0RF1LC_1LD1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18463_01 : ~halts (TM_from_str "1RB0LD_0RC1RG_0LD1RA_0RE0RG_1LF1LD_0LA---_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18463_02 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RD0LA_0RE1LG_1LF1RC_0LC0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18463_03 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RD0RF_0RE0RD_1LF1RC_0LG---_0LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18463_04 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RD0RF_0RE0RD_1LF1RC_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18463_05 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RD1RF_0RE0RD_1LF1RC_0LG---_0LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18463_06 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RD1RF_0RE0RD_1LF1RC_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18463_07 : ~halts (TM_from_str "1RB0LD_1LB0RC_---0RD_1LE1RF_0LF0RA_1RG1LE_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18463_08 : ~halts (TM_from_str "1RB0LD_1LB1RC_1RE0LD_1LA1RD_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18463_09 : ~halts (TM_from_str "1RB0LD_1LB1RC_1RE0LD_1LA1RD_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18463_10 : ~halts (TM_from_str "1RB0LD_1LB1RC_1RE1LA_1LA1RB_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18463_11 : ~halts (TM_from_str "1RB0LD_1LB1RC_1RE1LA_1LA1RD_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18463_12 : ~halts (TM_from_str "1RB0LD_1LC---_0LA0RA_1LE0RF_1RD0RG_1RE1RC_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18463_13 : ~halts (TM_from_str "1RB0LD_1LC---_0LE0RA_0RB1RF_1RF0LA_0RG0RF_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18463_14 : ~halts (TM_from_str "1RB0LD_1LC---_0LF0RA_0RE0RC_1LC1RF_1RG0LA_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
