(* SBC7_18504.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18504) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18504_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RG_0RE0LC_1LB0RF_1LB---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18504_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RG_0RE0LC_1LB1RF_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18504_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RG_1LC1LA_1RF1LA_---1RB_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18504_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RG_1LC1LA_1RF1LA_---1RB_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18504_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RG_1LC1LA_1RF1LG_---1RB_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18504_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RG_1LC1LA_1RF1RD_---1RB_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18504_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RG_1LE1RD_1RC0RF_---0LC_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18504_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD0LD_1LA1LD_1RG1RF_---0RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18504_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD0LD_1LA1RD_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18504_09 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD0RB_1LC1RA_1LF0LG_---0LE_1LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18504_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_0RG0LE_1LA0LG_1RB---_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_18504_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_0RG0LE_1LA1RC_0RB---_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_18504_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_0RG0LE_1LA1RC_0RB---_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18504_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_0RG0LE_1LA1RC_0RG---_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18504_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_0RG0LE_1LA1RC_1RB---_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.
