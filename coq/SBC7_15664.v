(* SBC7_15664.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15664) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15664_00 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0RD_0RG0LC_0RF---_0LA1LG_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_15664_01 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_0LD0RF_0RG1RB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_15664_02 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_1LD0RF_0RG1RB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_15664_03 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_1LD0RF_0RG1RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_15664_04 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_1LD0RF_0RG1RB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_15664_05 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_1LD0RF_0RG1RB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_15664_06 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_1LD0RF_0RG1RB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15664_07 : ~halts (TM_from_str "1RB1LC_1RC1RE_1RD0RF_1LE0RG_1LF0LA_1LG1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LE_1LD0LF_1RE0LG_1RF0RA_1RG1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15664_08 : ~halts (TM_from_str "1RB1LC_1RC1RE_1RD0RF_1LE0RG_1LF0LA_1RE1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LE_1LD0LF_1RE0LG_1RF0RA_1LE1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15664_09 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LA1LD_0LE1RA_1RA---_0RB0RG_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15664_10 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0RE_1LA1RD_0RG0LC_0RG---_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15664_11 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0RE_1LA1RD_0RG0LC_1RB---_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15664_12 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0RE_1LA1RD_0RG0LC_1RB---_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15664_13 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0RG_1RE0RD_1LF1RB_0LA0LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LF_0RD0LG_1LE0LD_1RF1LB_0RA0RF_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F D [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15664_14 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LE_1LE---_1RA1LE_0RB0RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
