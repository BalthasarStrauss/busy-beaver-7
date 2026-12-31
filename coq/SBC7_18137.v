(* SBC7_18137.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18137) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18137_00 : ~halts (TM_from_str "1RB0LC_0LA0LF_1RD0LD_1RE1RG_1LF---_0RB0RD_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18137_01 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD0LD_0RE1RA_1RF---_1LB0RA_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18137_02 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD0LD_0RE1RG_1RF---_1LB0RA_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18137_03 : ~halts (TM_from_str "1RB0LC_0LA0RE_0RD0RB_1LE0RF_1LF---_1RG0LA_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18137_04 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0LF_1RE---_1RF1RB_0RG0RF_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_18137_05 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RB1RE_0RA0RF_1RE0RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_18137_06 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RB1RE_0RA0RF_1RE0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18137_07 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE---_0RA0RF_0LG0RG_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18137_08 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE---_0RA0RF_1RG0RG_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18137_09 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RF_0LF1LF_---1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18137_10 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RG_0RA0LF_0RD1RF_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18137_11 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RG_0RA0LF_0RD1RF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18137_12 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RG_0RF0RD_1RA0LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18137_13 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RG_0RF0RG_0LC---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18137_14 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RG_0RF1LB_0RB---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
