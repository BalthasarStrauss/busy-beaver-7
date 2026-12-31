(* SBC7_15665.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15665) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15665_00 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LE_1LE---_1RA1LE_0RB0RG_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15665_01 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0RC_1LE1RG_0LB0RF_1LE0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15665_02 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0RC_1LE1RG_0LB0RG_1LE---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15665_03 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0RC_1LE1RG_0LB0RG_1LE---_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=110 d1a=- *)
Lemma sbc7_15665_04 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0RE_1RE1LA_0RB0LC_---1RG_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;1] [1] [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_15665_05 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD1LG_---0LE_1RF1LA_1LA0RB_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD1RG_---0RE_1LF1RA_1RA0LB_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [0] [1] [1;0;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15665_06 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_0LE---_1RA1LE_0RB0RG_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15665_07 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_1LC---_1RA1LE_0RB0LG_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15665_08 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_1LC---_1RA1LE_0RB0RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15665_09 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_1LC---_1RA1LE_0RB0RG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15665_10 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_1LC---_1RA1LE_0RB0RG_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15665_11 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_1LC---_1RA1LE_0RB0RG_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_15665_12 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LA1RD_0RE1LD_1RB0RF_0RC0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A E C [0] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15665_13 : ~halts (TM_from_str "1RB1LC_1RC1RG_0RD0LF_1LE---_0RF0RB_1RA1LF_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15665_14 : ~halts (TM_from_str "1RB1LC_1RC1RG_0RD0LF_1LE---_1RA0RB_1RA1LF_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
