(* SBC7_15372.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15372) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15372_00 : ~halts (TM_from_str "1RB1LB_1RC1RC_0LD1RE_1RA0LC_1LD1RF_0RD0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15372_01 : ~halts (TM_from_str "1RB1LB_1RC1RC_1LD1RE_---0LE_0RF1LF_1LA0RG_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15372_02 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LA0LD_1RE1LA_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15372_03 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LA0LD_1RE1LA_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15372_04 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LD0LD_1RE1LA_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15372_05 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LD0LD_1RE1LA_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15372_06 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LD0LE_1LA0RE_1LF1LC_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LD_0RD0RE_1RA0LE_1RF1RC_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C F [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15372_07 : ~halts (TM_from_str "1RB1LB_1RC1RD_0RD1RF_0RE0LD_1LF1RA_0LG---_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15372_08 : ~halts (TM_from_str "1RB1LB_1RC1RD_1LA0RF_1LG1RE_0RC1LC_1RD0LD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15372_09 : ~halts (TM_from_str "1RB1LB_1RC1RD_1LD0RD_0RG0LE_---1LF_0LC1RD_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15372_10 : ~halts (TM_from_str "1RB1LB_1RC1RD_1LD1LE_0RG0LC_0LF0RB_0LB---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_15372_11 : ~halts (TM_from_str "1RB1LB_1RC1RE_0RD0RG_1LA0RB_1RD0LF_1LE0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [0] [1] [0;0;1] [0;1;1] [0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15372_12 : ~halts (TM_from_str "1RB1LB_1RC1RE_0RD1LD_1LA0RG_1LF1RC_---0LC_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15372_13 : ~halts (TM_from_str "1RB1LB_1RC1RE_0RD1RC_1LE0RB_0LF---_1RG0LG_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15372_14 : ~halts (TM_from_str "1RB1LB_1RC1RF_1LD0RG_1LA0LE_---0LC_0LE0RA_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.
