(* SBC7_16664.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16664) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16664_00 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE1LF_0LF1RG_0RB1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE1RF_0RF1LG_0LB1RD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16664_01 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LF_1LE0LG_1LA1LA_---1LD_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RF_1RE0RG_1RA1RA_---1RD_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16664_02 : ~halts (TM_from_str "1RB1RC_0LA0RB_1RD---_0LE0RA_0RC1RF_1LG0LD_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_16664_03 : ~halts (TM_from_str "1RB1RC_0LA0RB_1RD---_1LE0RA_0RG0LF_0LG0LD_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16664_04 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_0LE1RG_1RF0LC_1LF0LG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16664_05 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_0LE1RG_1RF0LE_1LF0LG_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16664_06 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_1LE1RA_0LF1RD_1RE0LG_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16664_07 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_1LE1RF_0LF---_0RB0LG_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16664_08 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_1LE1RF_0LF0LF_0RB0LG_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16664_09 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_1LE1RF_0LF0LF_0RB0LG_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16664_10 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_1LE1RF_0LF0LF_0RB1LG_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16664_11 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_1LE1RF_0LF0LG_0RB1LG_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16664_12 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_1LE1RF_0LF0RG_0RB0LG_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16664_13 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_1LE1RF_0LF1RG_0RB1LE_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16664_14 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_1LE1RF_0RF0LF_0RB1LG_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
