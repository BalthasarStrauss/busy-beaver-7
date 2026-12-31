(* SBC7_14250.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14250) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14250_00 : ~halts (TM_from_str "1RB0LF_1LC1LF_1LF0RD_0LA0LE_0RC---_0LG0RF_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_1RF0LD_0RA0RE_0LC---_0RG0LF_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14250_01 : ~halts (TM_from_str "1RB0LF_1LC1LF_1LG0LD_0LE0LC_1LA1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_1RG0RD_0RE0RC_1RA1RG_0LA1LF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14250_02 : ~halts (TM_from_str "1RB0LF_1LC1LF_1RA0LD_0RE1LG_0LC---_0LD0RF_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_1LA0RD_0LE1RG_0RC---_0RD0LF_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14250_03 : ~halts (TM_from_str "1RB0LF_1LC1LF_1RA0LD_1RE0LA_1RB---_1RB0RG_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14250_04 : ~halts (TM_from_str "1RB0LF_1LC1LF_1RA0LD_1RE0LE_1RB0LA_---0RG_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14250_05 : ~halts (TM_from_str "1RB0LF_1LC1LF_1RA0LD_1RE0LE_1RB0LE_---0RG_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14250_06 : ~halts (TM_from_str "1RB0LF_1LC1LF_1RB0LD_0LE0LE_1LB---_0LB1RG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_1LB0RD_0RE0RE_1RB---_0RB1LG_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14250_07 : ~halts (TM_from_str "1RB0LF_1LC1LF_1RB0RD_0LA1LE_0RB---_0LG0RF_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_1LB0LD_0RA1RE_0LB---_0RG0LF_1LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14250_08 : ~halts (TM_from_str "1RB0LF_1LC1LF_1RD0LD_0LE0LC_1LA1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_1LD0RD_0RE0RC_1RA1RG_0LA1LF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14250_09 : ~halts (TM_from_str "1RB0LF_1LC1LG_0LA0RD_1RE1RE_1LA1RB_1LG---_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_0RA0LD_1LE1LE_1RA1LB_1RG---_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14250_10 : ~halts (TM_from_str "1RB0LF_1LC1LG_0LD0LB_1LE---_1RA0LF_0LB1RA_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_0RD0RB_1RE---_1LA0RF_0RB1LA_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14250_11 : ~halts (TM_from_str "1RB0LF_1LC1LG_0LD1LC_1RE0LB_1RA0LB_---0RD_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_0RD1RC_1LE0RB_1LA0RB_---0LD_1LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14250_12 : ~halts (TM_from_str "1RB0LF_1LC1LG_0LD1LC_1RE0LB_1RA1RA_---0RD_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_0RD1RC_1LE0RB_1LA1LA_---0LD_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14250_13 : ~halts (TM_from_str "1RB0LF_1LC1LG_0RA0LD_0LE---_1LF0RC_0LC0LB_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_0LA0RD_0RE---_1RF0LC_0RC0RB_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14250_14 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LA1LD_1LE0RE_1RC0RA_1LB---_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.
